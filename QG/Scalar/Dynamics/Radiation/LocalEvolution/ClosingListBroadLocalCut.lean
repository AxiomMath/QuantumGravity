import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadColumnHit
import QG.Scalar.Dynamics.Radiation.Shares.BroadHigh
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection

/-! Joining and enlarging the support cuts on a local column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Recognition
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Sector support with simultaneous energy, frequency, high-energy and infrared cuts. -/
def BroadLocalCut (c : Constants) (W : Windows) (l d R h g u r s : ℝ)
    (v : completedHilbert.E) : Prop :=
  ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
    (freeTotal c.hbar k).1 ∈ newtonColourBand d u ∧
    s*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 ∧
    (∑ i, if l^h/l < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ (l^h/l)*R ∧
    (∑ i, if c.hbar*‖k i‖ < l^(-g) then c.hbar*‖k i‖ else 0) ≤ r

/-- Cutting the energy and frequency of the first approximation preserves
its high-energy and infrared caps. -/
theorem broad_local_join (c : Constants) (W : Windows) (l d R h g u r s : ℝ)
    {y v w : completedHilbert.E} {a b : ℝ}
    (hv : ‖y-v‖ ≤ a) (hw : ‖y-w‖ ≤ b) (hN : ‖v‖ ≤ ‖y‖)
    (hParts : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
      (∑ i, if l^h/l < c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ≤ (l^h/l)*R ∧
      (∑ i, if c.hbar*‖k i‖ < l^(-g) then c.hbar*‖k i‖ else 0) ≤ r)
    (hDouble : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      (freeTotal c.hbar k).1 ∈ newtonColourBand d u ∧
      s*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2) :
    ∃ z, ‖y-z‖ ≤ a+4*b ∧ ‖z‖ ≤ ‖y‖ ∧ BroadLocalCut c W l d R h g u r s z := by
  have hBand : MeasurableSet (newtonColourBand d u) := measurableSet_Icc
  have hwBand : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      (freeTotal c.hbar k).1 ∈ newtonColourBand d u := by
    intro m
    filter_upwards [hDouble m] with k hk hn
    exact (hk hn).1
  have hwFreq : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m w k ≠ 0 →
      s*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 := by
    intro m
    filter_upwards [hDouble m] with k hk hn
    exact (hk hn).2
  obtain ⟨hNearBand, hNormBand, hWaveBand⟩ := (broad_wave_energy c hBand).join hv hw hwBand
  obtain ⟨P, hP⟩ := broad_wave_frequency c (s*(W.stage (l^5):ℝ)^(-(23/32):ℝ))
  obtain ⟨hNear, hNorm, hWave⟩ := hP.join hNearBand hw hwFreq
  refine ⟨P ((base c).F.energy.P (newtonColourBand d u) v),
    hNear.trans_eq (by ring), hNorm.trans (hNormBand.trans hN), ?_⟩
  intro m
  filter_upwards [hWave m, hWaveBand m, hParts m] with k hFreq hEnergy hCaps hn
  obtain ⟨hf, hBandNZ⟩ := hFreq hn
  obtain ⟨he, hvNZ⟩ := hEnergy hBandNZ
  exact ⟨he, hf, hCaps hvNZ⟩

private theorem broad_cut_leg_sum_mono (c : Constants) {m : ℕ} (k : Shell m)
    {P Q : Space3 → Prop} (hPQ : ∀ p, P p → Q p) :
    (∑ i, if P (k i) then c.hbar*‖k i‖ else 0) ≤
      ∑ i, if Q (k i) then c.hbar*‖k i‖ else 0 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : P (k i)
  · rw [ite_eq_left hp, ite_eq_left (hPQ _ hp)]
  · rw [ite_eq_right hp]
    split
    · exact mul_nonneg c.quantum.le (norm_nonneg _)
    · exact le_rfl

/-- The local cuts imply the support bounds at the fixed comparison thresholds. -/
theorem BroadLocalCut.loosen {c : Constants} {W : Windows} {l d R h g u r s : ℝ}
    {v : completedHilbert.E} (hc : BroadLocalCut c W l d R h g u r s v)
    (hl : 1 ≤ l) (hd : 0 < d) (hR : 1 ≤ R) (hR' : R ≤ l^(41/100:ℝ))
    (hh : h ≤ 1/100) (hg : g ≤ 19/10) (hu : u ≤ 1/2) (hr : r ≤ d/2000)
    (hs : 32 ≤ s) :
    BroadHighCap (base c) (l^(1/100:ℝ)/l) (l^(1/100:ℝ)*R/l) v ∧
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ newtonColourBand d (1/2) ∧
        (∀ i, c.hbar*‖k i‖ ≤ l^(-(56/100):ℝ)) ∧
        (∑ i, if c.hbar*‖k i‖ < l^(-(19/10):ℝ) then c.hbar*‖k i‖ else 0) ≤ d/2000 ∧
        32*(W.stage (l^5):ℝ)^(-(23/32):ℝ) < ∑ i, frequency c (k i)^2 := by
  let H := l^h/l
  let H₀ := l^(1/100:ℝ)/l
  have hl₀ := zero_lt_one.trans_le hl
  have hH : H ≤ H₀ :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hl hh) hl₀.le
  have hHA : H ≤ H*R := le_mul_of_one_le_right (by dsimp [H]; positivity) hR
  have hATop : H*R ≤ l^(-(56/100):ℝ) := calc
    H*R ≤ H₀*l^(41/100:ℝ) :=
      mul_le_mul hH hR' (zero_le_one.trans hR) (by dsimp [H₀]; positivity)
    _ = l^(-(58/100):ℝ) := by
      dsimp [H₀]
      rw [← Real.rpow_sub_one hl₀.ne', ← Real.rpow_add hl₀]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hLow : l^(-(19/10):ℝ) ≤ l^(-g) :=
    Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hg)
  have hFreq : 32*(W.stage (l^5):ℝ)^(-(23/32):ℝ) ≤
      s*(W.stage (l^5):ℝ)^(-(23/32):ℝ) :=
    mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  constructor
  · intro m
    filter_upwards [hc m] with k hk σ hσ
    have hn : completedSectors.wave m v k ≠ 0 := fun hz => hσ (congrFun hz σ)
    have hSum := broad_cut_leg_sum_mono c k (P := fun p => H₀ < c.hbar*‖p‖)
      (Q := fun p => H < c.hbar*‖p‖) (fun _ hp => hH.trans_lt hp)
    calc
      _ ≤ _ := hSum
      _ ≤ H*R := (hk hn).2.2.1
      _ ≤ H₀*R := mul_le_mul_of_nonneg_right hH (zero_le_one.trans hR)
      _ = _ := div_mul_eq_mul_div _ _ _
  · intro m
    filter_upwards [hc m] with k hk hn
    obtain ⟨he, hf, hHigh, hInfrared⟩ := hk hn
    refine ⟨QG.Scalar.Laboratory.newton_colour_mono hd hu he, ?_, ?_, hFreq.trans_lt hf⟩
    · intro i
      apply le_trans ?_ hATop
      by_cases hi : H < c.hbar*‖k i‖
      · have hTerm (j : Fin m) :
            0 ≤ (if H < c.hbar*‖k j‖ then c.hbar*‖k j‖ else 0) := by
          split
          · exact mul_nonneg c.quantum.le (norm_nonneg _)
          · exact le_rfl
        have hOne := Finset.single_le_sum (fun j _ => hTerm j) (Finset.mem_univ i)
        rw [ite_eq_left hi] at hOne
        exact hOne.trans hHigh
      · exact (le_of_not_gt hi).trans hHA
    · have hSum := broad_cut_leg_sum_mono c k
        (P := fun p => c.hbar*‖p‖ < l^(-(19/10):ℝ))
        (Q := fun p => c.hbar*‖p‖ < l^(-g)) (fun _ hp => hp.trans_le hLow)
      exact hSum.trans (hInfrared.trans hr)

end QG.Scalar.Dynamics.Radiation
