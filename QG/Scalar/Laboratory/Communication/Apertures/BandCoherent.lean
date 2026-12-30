import QG.Scalar.Laboratory.Communication.Apertures.BandRead
import QG.Scalar.Laboratory.Controls.HighPackets
import QG.Scalar.Laboratory.Controls.LabFrameSynthesis

/-! The larger frame read on ordinary exponential vectors factors as
the scalar forty-band amplitude times the original low coherent vector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson Canonical.InstalledSupply
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets
open private labelBand_radius_le from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private splitHigh_pull from QG.Scalar.Laboratory.Controls.LabFrameSynthesis

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {j : ℕ}

theorem eventually_separatedBands (x : Realized c) :
    ∀ᶠ j : ℕ in atTop, SeparatedBands x j := by
  filter_upwards [eventually_ge_atTop 2, carrier_atTop.eventually
    (eventually_ge_atTop (lowEdge x + 1))] with j hj hc
  refine ⟨hj, fun i k hk => ?_⟩
  have hb : carrier j ≤ bandSlot j i :=
    le_mul_of_one_le_left (zero_le_one.trans (QG.Scalar.Laboratory.one_le_carrier j))
      (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
  linarith [(abs_lt.mp (hk.trans_le (labelBand_radius_le hj))).1]

private theorem bandProduct_mem (c : Constants) (j : ℕ) {f : Amp} (hf : Amplitude f) :
    Integrable (bandProduct c j f) ∧ MemLp (bandProduct c j f) 2 volume := by
  let V := {p : Forty | highSupport c j p}
  have hm : MeasurableSet V := by
    rw [show V = ⋂ i : Fin 40,
      {p : Forty | |c.length * ‖p i‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)} by
        ext p
        simp [V, highSupport]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt ((measurable_pi_apply i).norm.const_mul _ |>.sub_const _ |>.abs) measurable_const
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  let bound (i : Fin 40) := (bandSlot j i + (j : ℝ)^(-3 : ℤ)) / c.length
  obtain ⟨R,hR⟩ := (finite_range bound).bddAbove
  have hBound : V ⊆ Metric.closedBall (0 : Forty) (max 0 R) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    refine le_trans (b := bound i) ?_ ((hR (mem_range_self i)).trans (le_max_right _ _))
    rw [show bound i = _ from rfl, le_div_iff₀' hLen]
    linarith [(abs_lt.mp (hp i)).2]
  have hVol := measure_mono hBound |>.trans_lt
    ((isCompact_closedBall (0 : Forty) (max 0 R)).measure_lt_top (μ := volume))
  have h₁ := memLp_indicator_const 2 hm.nullMeasurableSet (1 : ℂ) (.inr hVol.ne)
  have h₂ := (product_mem (f := fun _ : Fin 40 => f) (fun _ => hf) (fun _ => sc)).indicator
    hm.nullMeasurableSet
  have he : bandProduct c j f = V.indicator (fun p => ∏ i, f (p i) sc) := by
    funext p
    simp [bandProduct, V, Set.indicator]
  rw [he]
  refine ⟨?_, h₂⟩
  convert h₁.integrable_mul h₂ using 1
  funext p
  by_cases hp : p ∈ V <;> simp [hp, productSector]

private theorem band_exponential (f g : Amp) (m : ℕ) (p : Forty) (k : Shell m)
    (a : Spins m) (hh : ∀ i, f (p i) = g (p i)) :
    (Real.sqrt (((40+m).factorial : ℝ) / m.factorial) : ℂ) *
      exponentialSector f (40+m) (Fin.append p k) (Fin.append (fun _ => sc) a) =
        (∏ i, g (p i) sc) * exponentialSector f m k a := by
  rw [Real.sqrt_div (by positivity)]
  simp only [exponentialSector, Fin.prod_univ_add, Fin.append_left, Fin.append_right, hh,
    Complex.ofReal_div]
  have hN : (Real.sqrt ((40+m).factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem bandRead_expVec_sum (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hj : SeparatedBands x j) {h g : Amp} (hh : Amplitude h) (hg : Amplitude g)
    (hhV : ∀ᵐ k ∂volume, k ∈ lowRegion x → h k = 0)
    (hgV : ∀ᵐ k ∂volume, k ∉ lowRegion x → g k = 0) :
    BandRead x j (S.expVec (h+g)) (fun p => bandProduct c j h p • S.expVec g) := by
  obtain ⟨h₁, h₂⟩ := bandProduct_mem c j hh
  refine ⟨h₁.smul_const _, (ContinuousLinearMap.toSpanSingleton ℂ (S.expVec g)).comp_memLp' h₂, ?_⟩
  intro m
  have hOutside : ∀ᵐ p : Forty ∂volume, ∀ i, p i ∉ lowRegion x → g (p i) = 0 :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 40 => (volume : Measure Space3)) i).ae hgV
  have hTail : ∀ᵐ k : Shell m ∂volume, ∀ i, (k i ∈ lowRegion x → h (k i) = 0) ∧
      (k i ∉ lowRegion x → g (k i) = 0) := ae_all_iff.mpr fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure Space3)) i).ae
      (hhV.and hgV)
  have hFull := splitHigh_pull (m := m) (S.exponential (amplitude_add hh hg) (40+m))
  filter_upwards [hFull, hOutside] with p hp ho
  filter_upwards [hp, hTail, S.exponential hg m,
    S.wave_smul m (bandProduct c j h p) (S.expVec g)] with k hpk hk hExp hs
  unfold splitHigh
  rw [hF]
  change S.wave _ _ _ = if _ then (fun a => if _ then _ * S.wave _ _ _ _ else 0) else 0
  rw [hs, Pi.smul_apply, hExp]
  by_cases hLow : ∀ i, k i ∈ lowRegion x
  · rw [ite_eq_left hLow]
    funext a
    by_cases hP : highSupport c j p
    · simp only [hP, ite_true, hpk, Pi.smul_apply, smul_eq_mul, bandProduct]
      have hHead (i : Fin 40) : (h+g) (p i) = h (p i) := by
        rw [Pi.add_apply, ho i (not_lt.mpr (hj.2 i _ (hP i))), add_zero]
      rw [band_exponential (h+g) h m p k a hHead]
      simp only [exponentialSector, Pi.add_apply, fun i => (hk i).1 (hLow i), Pi.zero_apply, zero_add]
    · simp [bandProduct, hP]
  · rw [ite_eq_right hLow]
    obtain ⟨i, hi⟩ := not_forall.mp hLow
    funext a
    have hz := (hk i).2 hi
    simp only [Pi.smul_apply, smul_eq_mul, exponentialSector]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz]; rfl), zero_div, mul_zero]
    rfl

end QG.Scalar.Measurements.Laboratory
