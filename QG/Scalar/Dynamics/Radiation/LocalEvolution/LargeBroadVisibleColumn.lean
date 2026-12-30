import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts

/-! Joint laboratory energy and momentum cuts for the displaced broad column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open private broad_hidden_sum_weaken from QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHiddenLab

/-- The laboratory column is rapidly approximated by a single column with
the energy band, leg cap, high-energy cap and strict infrared budget. -/
theorem BroadInputs.visible_margin {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (h : BroadInputs (base c) L R D v) {δ ξ p : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := L n * xNorm 0 (y n)^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) ((L n)^δ / L n) ((L n)^ξ * R n / L n) z ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ)) ∧
          (∀ i, c.hbar*‖k i‖ ≤ (L n)^(-(57/100):ℝ)) ∧
          (∑ i, if c.hbar*‖k i‖ < (L n)^(-(18/10):ℝ) then c.hbar*‖k i‖ else 0) ≤
            2*(L n)^(9/10:ℝ) := by
  have hp' := add_pos hp one_pos
  have hCuts := h.cuts completedSectors rfl hL hy.centre hδ hξ hp'
  filter_upwards [hL.eventually_ge_atTop 5, hCuts, h.lab_band hL hy hp', h.hidden_margin hL hy hp']
    with n hn hCuts hBand hHidden
  intro u d
  obtain ⟨a, ha, haNorm, haLeg, _, haHigh⟩ := hCuts
  obtain ⟨b, hb, _, hbBand⟩ := hBand
  obtain ⟨w, hw, _, hwHidden⟩ := hHidden
  let I := Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ))
  let E : Op completedHilbert := (base c).F.energy.P I
  have hI : MeasurableSet I := measurableSet_Icc
  have hE : BroadWaveMask (fun _ k => (freeTotal c.hbar k).1 ∈ I) E := broad_wave_energy c hI
  obtain ⟨hNearE, hNormE, hWaveE⟩ := hE.join ha hb (broad_wave_band_fixed c hI hbBand)
  obtain ⟨P, hP⟩ := broad_wave_hidden_cut c (L n) ((L n)^(-(18/10):ℝ))
  obtain ⟨hNearP, hNormP, hWaveP⟩ := hP.join hNearE hw hwHidden
  refine ⟨P (E a), ?_, hNormP.trans (hNormE.trans haNorm), ?_, ?_⟩
  · let ε := L n^(-(p+1))*D n
    have hl : 0 < L n := (by norm_num : (0:ℝ) < 5).trans_le hn
    have hε : 0 ≤ ε := mul_nonneg (Real.rpow_nonneg hl.le _) ((norm_nonneg _).trans haNorm)
    change ‖u - P (E a)‖ ≤ ε+2*ε+2*ε at hNearP
    calc
      _ ≤ 5*ε := hNearP.trans_eq (by ring)
      _ ≤ L n*ε := mul_le_mul_of_nonneg_right hn hε
      _ = _ := by
        dsimp only [ε]
        rw [← mul_assoc]
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hl, show (1:ℝ) + -(p+1) = -p by ring]
  · intro m
    filter_upwards [hWaveP m, hWaveE m, haHigh m] with k hWP hWE hHigh σ hσ
    have hz : completedSectors.wave m (P (E a)) k ≠ 0 := fun he => hσ (congrFun he σ)
    have hNZ := (hWE (hWP hz).2).2
    by_contra hFail
    apply hNZ
    funext τ
    by_contra hτ
    exact hFail (hHigh τ hτ)
  · intro m
    filter_upwards [hWaveP m, hWaveE m, haLeg m] with k hWP hWE hLeg hz
    obtain ⟨hHidden, hNonzeroE⟩ := hWP hz
    obtain ⟨hEnergy, hNonzero⟩ := hWE hNonzeroE
    exact ⟨hEnergy, fun i => le_of_not_gt fun hi => hNonzero (hLeg ⟨i, hi⟩), hHidden⟩

/-- The same visible column satisfies the inverse-square infrared budget. -/
theorem BroadInputs.visible_column {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := L n * xNorm 0 (y n)^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) ((L n)^(1/100:ℝ) / L n) ((L n)^(1/100:ℝ) * R n / L n) z ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ)) ∧
          (∀ i, c.hbar*‖k i‖ ≤ (L n)^(-(57/100):ℝ)) ∧
          (∑ i, if c.hbar*‖k i‖ < ((L n)^2)⁻¹ then c.hbar*‖k i‖ else 0) ≤
            2*(L n)^(9/10:ℝ) := by
  filter_upwards [h.visible_margin hL hy (δ := 1/100) (ξ := 1/100)
      (by norm_num) (by norm_num) hp, hL.eventually_ge_atTop 1] with n hMargin hl
  intro u d
  obtain ⟨z, hNear, hNorm, hHigh, hSupport⟩ := hMargin
  refine ⟨z, hNear, hNorm, hHigh, fun m => ?_⟩
  filter_upwards [hSupport m] with k hk hn
  obtain ⟨hEnergy, hLeg, hHidden⟩ := hk hn
  exact ⟨hEnergy, hLeg, (broad_hidden_sum_weaken c hl k).trans hHidden⟩

end QG.Scalar.Dynamics.Radiation
