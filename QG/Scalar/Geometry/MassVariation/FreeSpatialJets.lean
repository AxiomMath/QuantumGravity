import QG.Scalar.Geometry.Dirichlet.SpatialWord
import QG.Scalar.Geometry.Dirichlet.FieldMargins

/-! All spatial derivatives of smooth physical free data, in Fourier coordinates. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem field_spatialAxis {R : Amp → Function3}
    (L : Space3 → Phase →L[ℝ] ℝ)
    (hL : ∀ {y : Amp}, X 2 y → ∀ x, L x (coordinates 2 y) = R y x)
    (hShift : ∀ y x r, R (DS.translate (-x) y) r = R y (r+x))
    (hDiff : ∀ {y : Amp}, SmoothEnergy y → ContDiff ℝ 1 (R y))
    {y : Amp} (hy : SmoothEnergy y) (k : Axis) :
    partialD (R y) k = -(R (spatialAxis k y)) := by
  funext x
  obtain ⟨hX, hd⟩ := spatialAxis_smooth 2 k hy
  have hd' := (L x).hasFDerivAt.comp_hasDerivAt 0 hd
  have he (t : ℝ) : L x (coordinates 2 (DS.translate (t • axis k) y)) =
      R y (x - t • axis k) := by
    rw [hL (X_translate (hy 2) _)]
    simpa only [neg_neg, sub_eq_add_neg] using hShift y (-(t • axis k)) x
  have hLine : HasDerivAt (fun t : ℝ => x - t • axis k) (-axis k) 0 := by
    simpa only [one_smul, zero_sub] using (((hasDerivAt_id' (0 : ℝ)).smul_const (axis k)).const_sub x)
  have hPhys := ((hDiff hy).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine
    (by simp)
  have h := (hd'.congr_of_eventuallyEq (.of_forall fun t => (he t).symm)).unique hPhys
  rw [hL hX, map_neg] at h
  simpa only [neg_neg, Pi.neg_apply, partialD] using (congrArg (fun z : ℝ => -z) h).symm

theorem position_spatialAxis {y : Amp} (hy : SmoothEnergy y) (i : Component) (k : Axis) :
    partialD (position y i) k = -(position (spatialAxis k y) i) :=
  field_spatialAxis (R := fun y => position y i) (positionEvaluation 2 i)
    (fun h x => positionEvaluation_eq le_rfl h i x)
    (fun y => position_translate_neg y i) (fun h => (Energy.position_smooth h i).of_le (by decide)) hy k

theorem velocity_spatialAxis {y : Amp} (hy : SmoothEnergy y) (i : Component) (k : Axis) :
    partialD (velocity y i) k = -(velocity (spatialAxis k y) i) :=
  field_spatialAxis (R := fun y => velocity y i) (velocityEvaluation 2 i)
    (fun h x => velocityEvaluation_eq le_rfl h i x)
    (fun y => velocity_translate_neg y i) (fun h => Energy.velocity_smooth h i) hy k

/-- Smooth free-data jets stay physical Fourier fields. Each nonzero
spatial derivative of position and every derivative of velocity is in L². -/
theorem free_spatial_jets {y : Amp} (hy : SmoothEnergy y) (i : Component) (l : List Axis) :
    (MemLp (spatialDerivative (position y i) l) ∞ volume ∧
      (l ≠ [] → MemLp (spatialDerivative (position y i) l) 2 volume)) ∧
    MemLp (spatialDerivative (velocity y i) l) ∞ volume ∧
      MemLp (spatialDerivative (velocity y i) l) 2 volume := by
  have hPoint {v : Amp} (hv : SmoothEnergy v) :
      MemLp (position v i) ∞ volume ∧ MemLp (velocity v i) ∞ volume := by
    obtain ⟨M, _, hM⟩ := pointwiseFields_xNorm_two
    have hsum (x : Space3) : 0 ≤ ∑ j, ‖partialD (position v i) j x‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact ⟨memLp_top_of_bound (Energy.position_smooth hv i).continuous.aestronglyMeasurable
      (M * xNorm 2 v) (.of_forall fun x => by linarith [hM v hv i x, hsum x, norm_nonneg (velocity v i x)]),
      memLp_top_of_bound (Energy.velocity_smooth hv i).continuous.aestronglyMeasurable
      (M * xNorm 2 v) (.of_forall fun x => by linarith [hM v hv i x, hsum x, norm_nonneg (position v i x)])⟩
  have hdNeg (f : Function3) (a : List Axis) :
      spatialDerivative (-f) a = -(spatialDerivative f a) := by
    induction a with
    | nil => rfl
    | cons k a h =>
      change partialD (spatialDerivative (-f) a) k = _
      rw [h]
      funext x
      simp only [partialD, spatialDerivative, List.foldr_cons, fderiv_neg, neg_apply,
        Pi.neg_apply]
  induction l using List.reverseRecOn generalizing y with
  | nil =>
    exact ⟨⟨(hPoint hy).1, fun h => (h rfl).elim⟩, (hPoint hy).2,
      (velocityDerivative_l2_xNorm_two [] (by simp) hy i).1⟩
  | append_singleton l k ih =>
    have hY : SmoothEnergy (spatialAxis k y) := fun m => (spatialAxis_smooth m k hy).1
    have hQ : spatialDerivative (position y i) (l ++ [k]) =
        -spatialDerivative (position (spatialAxis k y) i) l := by
      rw [show spatialDerivative (position y i) (l ++ [k]) =
          spatialDerivative (partialD (position y i) k) l by simp [spatialDerivative, List.foldr_append]]
      rw [position_spatialAxis hy i k, hdNeg]
    have hP : spatialDerivative (velocity y i) (l ++ [k]) =
        -spatialDerivative (velocity (spatialAxis k y) i) l := by
      rw [show spatialDerivative (velocity y i) (l ++ [k]) =
          spatialDerivative (partialD (velocity y i) k) l by simp [spatialDerivative, List.foldr_append]]
      rw [velocity_spatialAxis hy i k, hdNeg]
    obtain ⟨⟨hQ', hQ₂⟩, hP', hP₂⟩ := ih hY
    refine ⟨⟨?_, fun _ => ?_⟩, ?_, ?_⟩
    · rw [hQ]
      exact hQ'.neg
    · rw [hQ]
      by_cases he : l = []
      · subst l
        have hh := (positionDerivative_l2_xNorm_two [k] (by simp) (by simp) hy i).1
        simpa only [List.nil_append] using hQ ▸ hh
      · exact (hQ₂ he).neg
    · rw [hP]
      exact hP'.neg
    · rw [hP]
      exact hP₂.neg

end QG.Scalar.Geometry.Dirichlet
