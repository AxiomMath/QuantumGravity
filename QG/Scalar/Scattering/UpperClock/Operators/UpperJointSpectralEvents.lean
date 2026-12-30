import QG.Spectral.Continuous
import QG.Recognition.JointDomains
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-! Coordinate intertwinings determine all joint Borel events. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open private boundedSub from QG.Spectral.Continuous

private theorem jointEvent_empty {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) : S.P ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (lawZero S MeasurableSet.empty v).mp measure_empty

private theorem jointEvent_compl {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) {U : Set X} (hU : MeasurableSet U) : S.P Uᶜ = 1 - S.P U := by
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply, one_apply_eq_self, ← boundedInd S hU.compl, ← boundedInd S hU]
  calc
    S.bounded (ind Uᶜ) v = S.bounded (1 - ind U) v := by
      congr 2
      funext x
      by_cases hx : x ∈ U <;> simp [ind, hx]
    _ = v - S.bounded (ind U) v := by
      rw [boundedSub S bbOne (indBB hU), boundedOne S]

/-- An intertwining on the individual coordinate events extends to
every event of the joint spectral resolutions. -/
theorem jointEvent_intertwine_of_coordinates {H : Hilbert} {ι : Type} [Fintype ι]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)]
    (S T : Spectral H ((i : ι) → E i)) (R : Op H)
    (h : ∀ i (U : Set (E i)), MeasurableSet U →
      S.P ((fun p => p i) ⁻¹' U) * R = R * T.P ((fun p => p i) ⁻¹' U))
    {U : Set ((i : ι) → E i)} (hU : MeasurableSet U) :
    S.P U * R = R * T.P U := by
  classical
  induction U, hU using MeasurableSpace.induction_on_inter
      (generateFrom_pi (α := E)).symm (isPiSystem_pi (α := E)) with
  | empty => rw [jointEvent_empty, jointEvent_empty, zero_mul, mul_zero]
  | basic V hV =>
    obtain ⟨A, hA, rfl⟩ := hV
    let box (I : Finset ι) : Set ((i : ι) → E i) := (↑I : Set ι).pi A
    have hm (I : Finset ι) : MeasurableSet (box I) :=
      (measurableSet_pi I.countable_toSet).mpr (Or.inl fun i _ => hA i (mem_univ _))
    have hb (I : Finset ι) : S.P (box I) * R = R * T.P (box I) := by
      induction I using Finset.induction_on with
      | empty =>
        simp [box, S.unit, T.unit]
      | @insert i I _ hi =>
        let B := (fun p : (j : ι) → E j => p i) ⁻¹' A i
        have hB : MeasurableSet B := measurable_pi_apply i (hA i (mem_univ _))
        have he : box (insert i I) = B ∩ box I := by
          ext p
          simp [box, B, Finset.coe_insert]
        rw [he, S.inter _ _ hB (hm I), T.inter _ _ hB (hm I), mul_assoc,
          hi, ← mul_assoc, h i (A i) (hA i (mem_univ _)), mul_assoc]
    simpa only [box, Finset.coe_univ] using hb Finset.univ
  | compl V hV hVR =>
    rw [jointEvent_compl S hV, jointEvent_compl T hV, sub_mul, mul_sub, one_mul, mul_one, hVR]
  | iUnion D hdisj hD hDR =>
    apply ContinuousLinearMap.ext
    intro v
    change S.P (⋃ i, D i) (R v) = R (T.P (⋃ i, D i) v)
    refine HasSum.unique (S.add D hD hdisj (R v)) ?_
    apply ((T.add D hD hdisj v).mapL R).congr_fun
    intro i
    exact DFunLike.congr_fun (hDR i) v

end QG.Scalar.Scattering
