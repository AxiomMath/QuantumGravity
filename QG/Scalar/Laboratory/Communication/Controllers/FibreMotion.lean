import QG.Scalar.Laboratory.Communication.Controllers.FibreSpace
import QG.Scalar.Laboratory.Communication.Controllers.ShiftAction
import QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedPolynomialProjection

/-! Each finite exhaustion gives a lab projection before any fit. The
rotation types, both signs and the reversal are retained on the nose. -/

noncomputable section
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Scattering.AnnularFrame
open private fibreSpace_closed from QG.Scalar.Laboratory.Communication.Controllers.FibreSpace
open private starProjection_intertwines from QG.Scalar.Scattering.AnnularFrames.CellAnnularFittedPolynomialProjection
open private physicalMate physicalMate_apply from QG.Scalar.Scattering.AnnularFrames.CellAnnularPhysicalPolynomialSymmetry
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {c : Constants} {x : Realized c} {j : ℕ} (D : Labels x j) (n : ℕ)

theorem fibreProjection_support : projection D (fibreProjection D n) := by
  let U := fibreSpace D n
  let S := x.θ.boundary.symmetry
  have hShift (a : Space3) : ∀ w ∈ U, shiftOrigin x 1 a w ∈ U := by
    apply fibreSpace_preserves D n (shiftOrigin x 1 a).toLinearMap (shiftOrigin x 1 a).continuous
    intro b v hv
    change shiftOrigin x 1 a (shiftOrigin x 1 b (D.U v)) ∈ _
    rw [shift_add]
    exact shifted_polynomial_mem D n _ v hv
  have hRot (A : Lorentz) (hA : A.L (1,0) = (1,0)) : ∀ w ∈ U, x.F.boost A w ∈ U := by
    apply fibreSpace_preserves D n (x.F.boost A).toLinearEquiv.toLinearMap (x.F.boost A).continuous
    intro b v hv
    change x.F.boost A (shiftOrigin x 1 b (D.U v)) ∈ _
    rw [shift_rest x A hA, ← selector_rest D A hA]
    exact shifted_polynomial_mem D n _ _ (physicalPolynomialSpan_rotation x n A hA _ hv)
  have hSign : ∀ w ∈ U, S.sign w ∈ U := by
    apply fibreSpace_preserves D n S.sign.toLinearEquiv.toLinearMap S.sign.continuous
    intro b v hv
    change x.θ.boundary.symmetry.sign (shiftOrigin x 1 b (D.U v)) ∈ _
    rw [← shift_sign, ← selector_sign]
    exact shifted_polynomial_mem D n _ _ (physicalPolynomialSpan_sign x n _ hv)
  have hMate : ∀ w ∈ U, S.mate w ∈ U := by
    have h := fibreSpace_preserves D n (physicalMate x).toLinearEquiv.toLinearMap
      (physicalMate x).continuous
    simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, physicalMate_apply] at h
    apply h
    intro b v hv
    rw [← shift_mate, ← selector_mate]
    exact shifted_polynomial_mem D n _ _ (physicalPolynomialSpan_mate x n _ hv)
  have hP := fibreProjection_isProjection D n
  refine ⟨hP.2, hP.1, (fibreProjection_selected D n).1, fibreProjection_finite D n, ?_, ?_, ?_, ?_⟩
  · intro a
    have hInv : Function.RightInverse (shiftOrigin x 1 (-a)) (shiftOrigin x 1 a) := by
      intro w
      rw [shift_add, add_neg_cancel, shift_zero]
    exact ContinuousLinearMap.ext fun v => starProjection_intertwines (shiftOrigin x 1 a).toLinearMap
      (shiftOrigin x 1 (-a)) hInv (shift_inner x a) U (hShift a) (hShift (-a)) v
  · intro A hA
    let T := x.F.boost A
    exact ContinuousLinearMap.ext fun v => starProjection_intertwines T.toLinearEquiv.toLinearMap
      T.symm T.apply_symm_apply T.inner_map_map U (hRot A hA)
      (fun w hw => by rw [inverse_boost]; exact hRot _ (vacancyInverse_rest A hA) _ hw) v
  · exact ContinuousLinearMap.ext fun v => starProjection_intertwines S.sign.toLinearEquiv.toLinearMap
      S.sign (QG.Scalar.Binding.RowSign.involutive S) S.sign.inner_map_map U hSign hSign v
  · intro v
    let T := physicalMate x
    have hApply (w : x.H.E) : T w = S.mate w := physicalMate_apply x w
    have hInv : Function.RightInverse S.mate T := fun w => by rw [hApply, S.involutive]
    have hInner (u w : x.H.E) : ⟪T u, T w⟫_ℂ = conj ⟪u, w⟫_ℂ := by
      simp only [hApply, S.anti]
    have hT (w : x.H.E) (hw : w ∈ U) : T w ∈ U := by
      rw [hApply]
      exact hMate w hw
    have h := starProjection_intertwines T.toLinearEquiv.toLinearMap S.mate hInv hInner U hT hMate v
    change U.starProjection (T v) = T (U.starProjection v) at h
    rw [hApply, hApply] at h
    exact h

end QG.Scalar.Measurements.Laboratory
