import QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard
import QG.Scalar.Scattering.UpperClock.Operators.UpperFreeNonatoms

/-! Null frontiers for the energy and positive subtraction mesh levels. -/

noncomputable section

open MeasureTheory Metric Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private outerSmallSquare_measurable from QG.Scalar.Fields.Returns.Closing.RareReturnOuterSubtractionGuard

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- A nonempty sector has no atom at any normalized energy level. -/
theorem bodyEnergy_level_null (c : Constants) (n : ℕ) (hn : 0 < n) (b : ℝ) :
    (volume : Measure (Shell n)) {k | Body.energy c k = b} = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have hEnergy (k : Shell (n+1)) : Body.energy c k = (freeTotal c.hbar k).1 / c.mass :=
      (freeTotal_div_mass c k).symm
    simpa only [hEnergy, div_eq_iff (mass_pos c).ne'] using
      freeTotal_energy_level_null c n (b * c.mass)

private def outerSmallSquareTerm (c : Constants) (B : ℝ) (p : Space3) : ℝ :=
  if frequency c p ≤ (Real.sqrt B)⁻¹ then frequency c p ^ 2 else 0

private theorem outerSmallSquare_level_null_of_active (c : Constants) (B b : ℝ)
    (n : ℕ) (i : Fin (n+1)) :
    (volume : Measure (Shell (n+1)))
      {k | frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∧ outerSmallSquare c B k = b} = 0 := by
  let S : Set (Shell (n+1)) :=
    {k | frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∧ outerSmallSquare c B k = b}
  have hFreq : Measurable (fun k : Shell (n+1) => frequency c (k i)) :=
    measurable_const.mul (measurable_pi_apply i).norm
  have hS : MeasurableSet S :=
    (measurableSet_le hFreq measurable_const).inter
      (measurableSet_eq_fun (outerSmallSquare_measurable c B (n+1)) measurable_const)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Space3) i
  have he : MeasurePreserving e.symm ((volume : Measure Space3).prod (volume : Measure (Shell n)))
      (volume : Measure (Shell (n+1))) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space3) i).symm _
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  change (volume : Measure (Shell (n+1))) S = 0
  rw [← he.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm (e.symm.measurable hS)]
  have hSlice (q : Shell n) :
      (volume : Measure Space3) ((fun p => (p, q)) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
    let a := b - ∑ j : Fin n, outerSmallSquareTerm c B (q j)
    refine measure_mono_null (t := sphere (0 : Space3) (Real.sqrt a / c.length)) ?_
      (Measure.addHaar_sphere volume 0 _)
    intro p hp
    change e.symm (p, q) ∈ S at hp
    have hHead : e.symm (p, q) i = p := by
      change Fin.insertNth (α := fun _ => Space3) i p q i = p
      simp
    have hTail (j : Fin n) : e.symm (p, q) (i.succAbove j) = q j := by
      change Fin.insertNth (α := fun _ => Space3) i p q (i.succAbove j) = q j
      simp
    have hActive : frequency c (e.symm (p, q) i) ≤ (Real.sqrt B)⁻¹ := hp.1
    rw [hHead] at hActive
    have hEq : (∑ j : Fin (n+1), outerSmallSquareTerm c B (e.symm (p, q) j)) = b := hp.2
    rw [Fin.sum_univ_succAbove _ i, hHead, outerSmallSquareTerm, ite_eq_left hActive] at hEq
    simp only [hTail] at hEq
    have hSq : frequency c p ^ 2 = a := eq_sub_of_add_eq hEq
    have hNonneg : 0 ≤ frequency c p := mul_nonneg hLength.le (norm_nonneg p)
    rw [mem_sphere, dist_zero_right, eq_div_iff hLength.ne', ← hSq, Real.sqrt_sq hNonneg]
    exact mul_comm ‖p‖ c.length
  rw [show (fun q : Shell n => (volume : Measure Space3) ((fun p => (p, q)) ⁻¹' (e.symm ⁻¹' S))) =
    fun _ => 0 from funext hSlice, lintegral_zero]

/-- Any positive value of the truncated square sum has a positive
summand, and fixing the other momenta puts that leg on a null sphere. -/
theorem outerSmallSquare_positive_level_null (c : Constants) (n : ℕ) (B b : ℝ) :
    (volume : Measure (Shell n)) {k | 0 < outerSmallSquare c B k ∧ outerSmallSquare c B k = b} = 0 := by
  cases n with
  | zero => simp [outerSmallSquare]
  | succ n =>
    let S (i : Fin (n+1)) : Set (Shell (n+1)) :=
      {k | frequency c (k i) ≤ (Real.sqrt B)⁻¹ ∧ outerSmallSquare c B k = b}
    refine measure_mono_null (t := ⋃ i, S i) ?_
      (measure_iUnion_null fun i => outerSmallSquare_level_null_of_active c B b n i)
    intro k hk
    have hSum : 0 < ∑ i : Fin (n+1), outerSmallSquareTerm c B (k i) := hk.1
    have hSome : ∃ i : Fin (n+1), 0 < outerSmallSquareTerm c B (k i) := by
      by_contra! h
      exact (not_lt_of_ge (Finset.sum_nonpos (fun i _ => h i))) hSum
    obtain ⟨i, hi⟩ := hSome
    have hActive : frequency c (k i) ≤ (Real.sqrt B)⁻¹ := by
      by_contra h
      simp [outerSmallSquareTerm, h] at hi
    exact Set.mem_iUnion.mpr ⟨i, hActive, hk.2⟩


end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
