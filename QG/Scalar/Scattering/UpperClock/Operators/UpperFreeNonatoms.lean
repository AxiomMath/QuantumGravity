import QG.Scalar.Scattering.Collision.Generators.Core
import QG.Boson.Cone
import QG.Scalar.Fields.Occupation.FockSector
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Non-atomic free energy at positive fitted cut boundaries. -/

noncomputable section
open Filter Set MeasureTheory Metric
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel Recognition

private theorem shell_level_null_of_slices (n : ℕ) {S : Set (Shell (n+1))}
    (hS : MeasurableSet S)
    (hzero : ∀ q : Shell n, (volume : Measure Space3) {p | Fin.cons p q ∈ S} = 0) :
    (volume : Measure (Shell (n+1))) S = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) 0).symm
  have hm : MeasurePreserving e.symm ((volume : Measure Space3).prod (volume : Measure (Shell n)))
      (volume : Measure (Shell (n+1))) := he
  rw [← hm.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hS)]
  have hz (q : Shell n) : (volume : Measure Space3) ((fun p => (p, q)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
    rw [show (fun p : Space3 => (p, q)) ⁻¹' (e.symm ⁻¹' S) = {p | Fin.cons p q ∈ S} by
      ext p
      simp only [mem_preimage, mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero, cast_eq]]
    exact hzero q
  rw [show (fun q : Shell n => (volume : Measure Space3) ((fun p => (p, q)) ⁻¹' (e.symm ⁻¹' S))) =
      fun _ => 0 from funext hz, lintegral_zero]

/-- Fixing all but one momentum leaves a sphere in that momentum. The
sphere is null in the Cartesian product measure even at radius zero. -/
theorem freeTotal_energy_level_null (c : Constants) (n : ℕ) (b : ℝ) :
    (volume : Measure (Shell (n+1))) {k | (freeTotal c.hbar k).1 = b} = 0 := by
  apply shell_level_null_of_slices n (measurableSet_eq_fun
    (by simp_rw [Boson.freeTotal_time]; fun_prop) measurable_const)
  intro q
  change (volume : Measure Space3) {p | (freeTotal c.hbar (Fin.cons p q)).1 = b} = 0
  rw [show {p : Space3 | (freeTotal c.hbar (Fin.cons p q)).1 = b} =
      sphere 0 ((b - ∑ i, c.hbar * ‖q i‖) / c.hbar) by
    ext p
    change (freeTotal c.hbar (Fin.cons p q)).1 = b ↔ _
    rw [Boson.freeTotal_time, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mem_sphere, dist_zero_right]
    rw [eq_div_iff c.quantum.ne']
    constructor <;> intro h <;> linarith]
  exact Measure.addHaar_sphere volume 0 _

/-- The positive spatial-radius cut has the same null-frontier property,
including at zero radius on every nonempty sector. -/
theorem freeTotal_radius_level_null (c : Constants) (n : ℕ) (b : ℝ) :
    (volume : Measure (Shell (n+1))) {k | ‖(freeTotal c.hbar k).2‖ = b} = 0 := by
  apply shell_level_null_of_slices n (measurableSet_eq_fun
    (by simp_rw [Boson.freeTotal_space]; fun_prop) measurable_const)
  intro q
  let Q : Space3 := ∑ i, q i
  change (volume : Measure Space3) {p | ‖(freeTotal c.hbar (Fin.cons p q)).2‖ = b} = 0
  rw [show {p : Space3 | ‖(freeTotal c.hbar (Fin.cons p q)).2‖ = b} =
      sphere (-Q) (b/c.hbar) by
    ext p
    change ‖(freeTotal c.hbar (Fin.cons p q)).2‖ = b ↔ _
    rw [Boson.freeTotal_space, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.smul_sum]
    change ‖c.hbar • p + c.hbar • Q‖ = b ↔ _
    rw [← smul_add, norm_smul, Real.norm_of_nonneg c.quantum.le, mem_sphere, dist_eq_norm, sub_neg_eq_add]
    rw [eq_div_iff c.quantum.ne', mul_comm c.hbar]]
  exact Measure.addHaar_sphere volume _ _

/-- The only possible vacuum contribution is energy zero. At each
positive boundary the full realized spectral event vanishes. -/
theorem freeEnergy_positive_point_projection (c : Constants) (x : Realized c)
    {b : ℝ} (hb : 0 < b) : x.F.energy.P {b} = 0 := by
  ext v : 1
  apply wave_extensionality x.F
  intro n
  rw [x.F.totalEnergy {b} (measurableSet_singleton b)]
  have hw := x.F.particles (Prod.fst ⁻¹' {b}) (measurable_fst (measurableSet_singleton b)) n v
  have hzero : x.F.wave n 0 =ᵐ[volume] 0 :=
    QG.Scalar.Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ n
  cases n with
  | zero =>
    filter_upwards [hw, hzero] with k hk h0
    have hz : (freeTotal c.hbar k).1 ≠ b := by
      simpa only [Boson.freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty] using hb.ne
    rw [zero_apply, h0]
    simpa only [mem_preimage, mem_singleton_iff, hz, ite_false, Pi.zero_apply] using hk
  | succ n =>
    have hs : ∀ᵐ k ∂(volume : Measure (Shell (n+1))), (freeTotal c.hbar k).1 ≠ b :=
      ae_iff.mpr (by simpa only [not_not] using freeTotal_energy_level_null c n b)
    filter_upwards [hw, hs, hzero] with k hk hz h0
    rw [zero_apply, h0]
    simpa only [mem_preimage, mem_singleton_iff, hz, ite_false, Pi.zero_apply] using hk

theorem freeEnergy_positive_point_law (c : Constants) (x : Realized c)
    {b : ℝ} (hb : 0 < b) (v : x.H.E) : x.F.energy.law v {b} = 0 := by
  rw [lawZero x.F.energy (measurableSet_singleton b) v, freeEnergy_positive_point_projection c x hb]
  rfl

end QG.Scalar.Scattering
