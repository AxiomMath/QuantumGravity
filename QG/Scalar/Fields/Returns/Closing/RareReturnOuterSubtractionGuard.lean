import QG.Scalar.Fields.Returns.Closing.RareReturnOuterCommonWindow

/-! The literal polarized outer guard on the physical Fock space. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering
open private outerDyadic outerVisibleCut outerVisibleSelected_measurable outerVisibleSelected_perm
  from QG.Scalar.Fields.Returns.Closing.RareReturnOuterVisibleCarrier
open private outer_highCount_zero from QG.Scalar.Fields.Returns.Closing.RareReturnOuterCountGuards

variable {H : Hilbert} {c : Constants} {x : Realized c}

private theorem outerSmallSquare_measurable (c : Constants) (B : ℝ) (n : ℕ) :
    Measurable (fun k : Shell n => outerSmallSquare c B k) := by
  unfold outerSmallSquare
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable (fun k : Shell n => frequency c (k i)) :=
    measurable_const.mul (measurable_pi_apply i).norm
  exact (h.pow_const 2).ite (measurableSet_le h measurable_const) measurable_const

/-- The original (P_B) event. The dyadic scale is the selected visible
dyad and the count is the total Fock occupation. -/
def outerSubtractionEligible (c : Constants) (first : ℕ) (B price : ℝ)
    {n : ℕ} (k : Shell n) : Prop :=
  5 ≤ n ∧ price < outerSmallSquare c B k ∧
    ∃ j, outerVisibleSelected c first j k ∧ B/128 ≤ outerDyadic j ∧ outerDyadic j ≤ 16*B

private theorem outerSubtractionEligible_measurable (c : Constants) (first : ℕ)
    (B price : ℝ) (n : ℕ) : MeasurableSet {k : Shell n | outerSubtractionEligible c first B price k} := by
  have hDyad : MeasurableSet {k : Shell n | ∃ j, outerVisibleSelected c first j k ∧
      B/128 ≤ outerDyadic j ∧ outerDyadic j ≤ 16*B} := by
    have he : {k : Shell n | ∃ j, outerVisibleSelected c first j k ∧
        B/128 ≤ outerDyadic j ∧ outerDyadic j ≤ 16*B} =
        ⋃ j, {k : Shell n | outerVisibleSelected c first j k} ∩
          {k : Shell n | B/128 ≤ outerDyadic j ∧ outerDyadic j ≤ 16*B} := by
      ext k
      simp
    rw [he]
    exact MeasurableSet.iUnion fun j =>
      (outerVisibleSelected_measurable c first j n).inter (MeasurableSet.const _)
  change MeasurableSet ({k : Shell n | 5 ≤ n} ∩
    ({k : Shell n | price < outerSmallSquare c B k} ∩ _))
  exact (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const (outerSmallSquare_measurable c B n)).inter hDyad)

private def outerSubtractionObservable (c : Constants) (first : ℕ) (B price : ℝ) :
    ShellObservable ℝ where
  value n k := if outerSubtractionEligible c first B price k then 1 else 0
  measurable n := measurable_const.ite (outerSubtractionEligible_measurable c first B price n)
    measurable_const
  perm n π k := by
    have h : outerSmallSquare c B (k ∘ π) = outerSmallSquare c B k :=
      Equiv.sum_comp π fun i =>
        if frequency c (k i) ≤ (Real.sqrt B)⁻¹ then frequency c (k i)^2 else 0
    simp only [outerSubtractionEligible, h, outerVisibleSelected_perm]
    split_ifs with hk <;> simp [hk]

/-- Physical projection of the original position-independent (P_B)
guard. The middle (M_B) is its product with the energy window. -/
def outerSubtractionProjection (S : Sectors H) (c : Constants) (first : ℕ) (B price : ℝ) :
    Op H := ((outerSubtractionObservable c first B price).spectral S).P {1}

private theorem outerSubtraction_mem (c : Constants) (first : ℕ) (B price : ℝ)
    {n : ℕ} (k : Shell n) :
    (outerSubtractionObservable c first B price).value n k ∈ ({1} : Set ℝ) ↔
      outerSubtractionEligible c first B price k := by
  change (if outerSubtractionEligible c first B price k then (1 : ℝ) else 0) ∈
    ({1} : Set ℝ) ↔ outerSubtractionEligible c first B price k
  by_cases h : outerSubtractionEligible c first B price k <;> simp [h]

/-- The rightmost guard in the actual polarized subtraction already
contains the total-count projection. -/
theorem outerSubtractionProjection_count (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (first : ℕ) (B price : ℝ) :
    (outerSubtractionProjection S c first B price).comp (x.F.number.P (Ici 5)) =
      outerSubtractionProjection S c first B price := by
  let A := outerSubtractionObservable c first B price
  let P := (ShellObservable.number.spectral S).P (Ici 5)
  rw [hF]
  ext v : 1
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S {1} (measurableSet_singleton 1) n (P v),
    A.spectral_event S {1} (measurableSet_singleton 1) n v,
    ShellObservable.number.spectral_event S (Ici 5) measurableSet_Ici n v] with k h₁ h₂ h₃
  change S.wave n ((A.spectral S).P {1} (P v)) k = S.wave n ((A.spectral S).P {1} v) k
  rw [h₁, h₂, h₃]
  split_ifs with hA hN
  · rfl
  · exfalso
    apply hN
    change (5 : ℝ) ≤ (n : ℝ)
    exact_mod_cast ((outerSubtraction_mem c first B price k).mp hA).1
  · rfl

/-- The whole original (P_B B_{near} M_B) compression is zero in
both orientations through count four. The middle and position tests
can be retained verbatim because the first input guard already kills
the vector. -/
theorem outerSubtractionRow_low_count (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (first : ℕ) (B price : ℝ) (near middle K : Op x.H)
    {v : x.H.E} (hv : finiteCount x 4 v) :
    let P := outerSubtractionProjection S c first B price
    P (near (middle (K (middle (near (P v)))))) = 0 := by
  intro P
  have hP : P v = 0 := by
    have h := DFunLike.congr_fun (outerSubtractionProjection_count S hF first B price) v
    change P (x.F.number.P (Ici 5) v) = P v at h
    rw [outer_highCount_zero hv, map_zero] at h
    exact h.symm
  simp only [hP, map_zero]

end QG.Scalar.Fields
