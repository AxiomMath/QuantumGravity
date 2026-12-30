import QG.Scalar.Laboratory.Dials.LabTriangleCalibration
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
import QG.Boson.Motion

/-! The installed laboratory triangle under a common spatial displacement or rotation. -/

noncomputable section

open scoped InnerProductSpace Matrix

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab

set_option autoImplicit false

private theorem lorentz_eq {A C : Lorentz} (h : A.L = C.L) : A = C := by
  cases A
  cases C
  cases h
  rfl

private theorem edge_shift (X : Forty) (a : Space3) (b : Bool) :
    edge (X + fun _ => a) b = edge X b := by
  simp only [edge, Pi.add_apply, add_sub_add_right_eq_sub]

theorem gram_shift (X : Forty) (a : Space3) : gram (X + fun _ => a) = gram X := by
  simp only [gram, edge_shift]

theorem pose_shift (X : Forty) (a : Space3) :
    QG.Scalar.Laboratory.LabTriangle.triangle.pose (X + fun _ => a) = QG.Scalar.Laboratory.LabTriangle.triangle.pose X := by
  let Y : Forty := X + fun _ => a
  change QG.Scalar.Laboratory.LabTriangle.pose Y = QG.Scalar.Laboratory.LabTriangle.pose X
  have hgood : Y ∈ QG.Scalar.Laboratory.LabTriangle.good ↔ X ∈ QG.Scalar.Laboratory.LabTriangle.good := by
    change 0 < determinant (gram Y) ↔ 0 < determinant (gram X)
    rw [show gram Y = gram X from gram_shift X a]
  by_cases h : X ∈ QG.Scalar.Laboratory.LabTriangle.good
  · have hframe : QG.Scalar.Laboratory.LabTriangle.frame Y = QG.Scalar.Laboratory.LabTriangle.frame X := by
      simp only [Y, QG.Scalar.Laboratory.LabTriangle.frame, QG.Scalar.Laboratory.LabTriangle.frameAxis, QG.Scalar.Laboratory.LabTriangle.third,
        QG.Scalar.Laboratory.LabTriangle.second, QG.Scalar.Laboratory.LabTriangle.residual, QG.Scalar.Laboratory.LabTriangle.first, edge_shift]
    apply lorentz_eq
    apply LinearEquiv.ext
    intro p
    rw [QG.Scalar.Laboratory.LabTriangle.pose_on_good (hgood.mpr h), QG.Scalar.Laboratory.LabTriangle.pose_on_good h, hframe]
  · rw [QG.Scalar.Laboratory.LabTriangle.pose, dite_eq_right (h ∘ hgood.mp), QG.Scalar.Laboratory.LabTriangle.pose, dite_eq_right h]

private theorem edge_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (X : Forty) (b : Bool) :
    edge (QG.Scalar.Binding.vacancyShellIsometry R 40 X) b = R (edge X b) := by
  simp only [edge, QG.Scalar.Binding.vacancyShellIsometry_apply, map_sub]

private theorem gram_isometry (R : Space3 ≃ₗᵢ[ℝ] Space3) (X : Forty) :
    gram (QG.Scalar.Binding.vacancyShellIsometry R 40 X) = gram X := by
  simp only [gram, edge_isometry, R.norm_map, R.inner_map_map]

theorem gram_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (X : Forty) :
    gram (QG.Scalar.Binding.vacancyShellIsometry (QG.Scalar.Binding.vacancyLorentzRotation A hA).val 40 X) = gram X :=
  gram_isometry (QG.Scalar.Binding.vacancyLorentzRotation A hA).val X

private theorem inner_cross_eq_det (p q r : Space3) :
    ⟪p, WithLp.toLp 2 (q.ofLp ⨯₃ r.ofLp)⟫_ℝ =
      (EuclideanSpace.basisFun Axis ℝ).toBasis.det ![p, q, r] := by
  let v : Axis → Space3 := ![p, q, r]
  have hmat : (EuclideanSpace.basisFun Axis ℝ).toBasis.toMatrix v =
      (Matrix.of ![p.ofLp, q.ofLp, r.ofLp]).transpose := by
    ext i j
    change (v j) i = (![p.ofLp, q.ofLp, r.ofLp] : Axis → Axis → ℝ) j i
    fin_cases j <;> rfl
  rw [Module.Basis.det_apply, hmat, Matrix.det_transpose]
  change _ = Matrix.det ![p.ofLp, q.ofLp, r.ofLp]
  rw [← triple_product_eq_det]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem cross_rotation (R : QG.Scalar.Binding.VacancyRotation) (q r : Space3) :
    WithLp.toLp 2 ((R.val q).ofLp ⨯₃ (R.val r).ofLp) =
      R.val (WithLp.toLp 2 (q.ofLp ⨯₃ r.ofLp)) := by
  apply ext_inner_left ℝ
  intro p
  obtain ⟨p, rfl⟩ := R.val.surjective p
  rw [R.val.inner_map_map, inner_cross_eq_det, inner_cross_eq_det]
  have hfamily : (![R.val p, R.val q, R.val r] : Axis → Space3) =
      R.val.toLinearEquiv.toLinearMap ∘ (![p, q, r] : Axis → Space3) := by
    funext i
    fin_cases i <;> rfl
  rw [hfamily, Module.Basis.det_comp, R.property, one_mul]

private theorem frameAxis_rotation (R : QG.Scalar.Binding.VacancyRotation) (X : Forty) (i : Axis) :
    QG.Scalar.Laboratory.LabTriangle.frameAxis (QG.Scalar.Binding.vacancyShellIsometry R.val 40 X) i =
      R.val (QG.Scalar.Laboratory.LabTriangle.frameAxis X i) := by
  let Y : Forty := QG.Scalar.Binding.vacancyShellIsometry R.val 40 X
  have hfirst : QG.Scalar.Laboratory.LabTriangle.first Y = R.val (QG.Scalar.Laboratory.LabTriangle.first X) := by
    simp only [Y, QG.Scalar.Laboratory.LabTriangle.first, edge_isometry, R.val.norm_map, map_smul]
  have hresidual : QG.Scalar.Laboratory.LabTriangle.residual Y = R.val (QG.Scalar.Laboratory.LabTriangle.residual X) := by
    rw [QG.Scalar.Laboratory.LabTriangle.residual, QG.Scalar.Laboratory.LabTriangle.residual, hfirst]
    rw [show edge Y true = R.val (edge X true) from edge_isometry R.val X true]
    simp only [R.val.inner_map_map, map_sub, map_smul]
  have hsecond : QG.Scalar.Laboratory.LabTriangle.second Y = R.val (QG.Scalar.Laboratory.LabTriangle.second X) := by
    simp only [QG.Scalar.Laboratory.LabTriangle.second, hresidual, R.val.norm_map, map_smul]
  have hthird : QG.Scalar.Laboratory.LabTriangle.third Y = R.val (QG.Scalar.Laboratory.LabTriangle.third X) := by
    simp only [QG.Scalar.Laboratory.LabTriangle.third, hfirst, hsecond, cross_rotation]
  change QG.Scalar.Laboratory.LabTriangle.frameAxis Y i = _
  fin_cases i
  · exact hfirst
  · exact hsecond
  · exact hthird

theorem pose_rest (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (X : Forty)
    (h : X ∈ QG.Scalar.Laboratory.LabTriangle.good) :
    QG.Scalar.Laboratory.LabTriangle.triangle.pose (QG.Scalar.Binding.vacancyShellIsometry (QG.Scalar.Binding.vacancyLorentzRotation A hA).val 40 X) =
      QG.Boson.composeBoost A (QG.Scalar.Laboratory.LabTriangle.triangle.pose X) := by
  let R := QG.Scalar.Binding.vacancyLorentzRotation A hA
  let Y : Forty := QG.Scalar.Binding.vacancyShellIsometry R.val 40 X
  have hY : Y ∈ QG.Scalar.Laboratory.LabTriangle.good := by
    change 0 < determinant (gram Y)
    rw [show gram Y = gram X from gram_rest A hA X]
    exact h
  have hframe : (QG.Scalar.Laboratory.LabTriangle.frame Y).toEuclideanLin =
      R.val.toLinearEquiv.toLinearMap.comp (QG.Scalar.Laboratory.LabTriangle.frame X).toEuclideanLin := by
    apply (EuclideanSpace.basisFun Axis ℝ).toBasis.ext
    intro i
    rw [show (EuclideanSpace.basisFun Axis ℝ).toBasis i = axis i by simp [axis]]
    change (QG.Scalar.Laboratory.LabTriangle.frame Y).toEuclideanLin (axis i) =
      R.val ((QG.Scalar.Laboratory.LabTriangle.frame X).toEuclideanLin (axis i))
    simp only [QG.Scalar.Laboratory.LabTriangle.frame_axis]
    exact frameAxis_rotation R X i
  apply lorentz_eq
  apply LinearEquiv.ext
  intro p
  change (QG.Scalar.Laboratory.LabTriangle.pose Y).L p = A.L ((QG.Scalar.Laboratory.LabTriangle.pose X).L p)
  rw [QG.Scalar.Laboratory.LabTriangle.pose_on_good hY, QG.Scalar.Laboratory.LabTriangle.pose_on_good h,
    QG.Scalar.Binding.vacancyLorentzRotation_apply A hA, hframe]
  rfl

end QG.Scalar.Measurements.Laboratory
