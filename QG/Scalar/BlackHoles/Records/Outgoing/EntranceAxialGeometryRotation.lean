import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

/-! Rotation of the derivatives and orientation tensor in the odd quadrupole. -/

noncomputable section

open Filter MeasureTheory Matrix
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.Null QG.Geometry QG.Scalar.Barriers QG.Scalar.Binding

open private axisRotation_mulVec axisRotation_rankOne axisRotation_project axisRotation_mat_mul
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
open private vacancyFrameBasis from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame

set_option maxHeartbeats 1200000

private theorem axial_partial_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Function3}
    (hY : Differentiable ℝ Y) (i : Axis) :
    partialD (Y ∘ U.symm) i =
      fun x => ∑ a, (axisRotation U).R i a * partialD Y a (U.symm x) := by
  let T := axisRotation U
  have hPoint : T.point = U.symm := by
    funext x
    simp [T, axisRotation, SpatialSimilarity.point, SpatialSimilarity.linear]
  funext x
  have h := T.partial_pull (hY (T.point x)) i
  rw [hPoint] at h
  simpa only [T, axisRotation, inv_one, one_mul, SpatialSimilarity.vec, Matrix.mulVec,
    dotProduct] using h

theorem entrance_cartesianHessian_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Function3}
    (hY : ContDiff ℝ 2 Y) (x : Space3) :
    cartesianHessian (Y ∘ U.symm) (U x) = (axisRotation U).mat (cartesianHessian Y x) := by
  let T := axisRotation U
  have hD (i : Axis) : Differentiable ℝ (partialD Y i) :=
    (partialD_smooth (m := 1) hY i).differentiable one_ne_zero
  ext i j
  change partialD (partialD (Y ∘ U.symm) i) j (U x) =
    (T.mat (cartesianHessian Y x)) i j
  rw [axial_partial_rotation U (hY.differentiable (by decide)) i]
  rw [partialD_sum Finset.univ
    (f := fun a y => (axisRotation U).R i a * partialD Y a (U.symm y))
    (fun a _ => ((hD a).comp U.symm.differentiable).differentiableAt.const_mul _) j]
  simp_rw [partialD_scale]
  have h₂ (a : Axis) :
      partialD (fun y => partialD Y a (U.symm y)) j (U x) =
        ∑ b, T.R j b * partialD (partialD Y a) b x := by
    change partialD (partialD Y a ∘ U.symm) j (U x) = _
    rw [axial_partial_rotation U (hD a) j]
    simp only [U.symm_apply_apply, T]
  simp only [h₂, SpatialSimilarity.mat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, cartesianHessian, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem entrance_sphereGradient_rotation (U : Space3 ≃ₗᵢ[ℝ] Space3) {Y : Function3}
    (hY : Differentiable ℝ Y) (x : Space3) :
    sphereGradient (Y ∘ U.symm) (U x) = U (sphereGradient Y x) := by
  let T := axisRotation U
  have hgrad : (fun i => partialD (Y ∘ U.symm) i (U x)) = T.R *ᵥ (fun i => partialD Y i x) := by
    funext i
    simp [axial_partial_rotation U hY i, T, Matrix.mulVec, dotProduct]
  apply WithLp.ofLp_injective
  change Project (U x) *ᵥ (fun i => partialD (Y ∘ U.symm) i (U x)) =
    fun i => U (sphereGradient Y x) i
  rw [hgrad, ← axisRotation_mulVec]
  change Project (U x) *ᵥ (T.R *ᵥ (fun i => partialD Y i x)) =
    T.R *ᵥ (Project x *ᵥ (fun i => partialD Y i x))
  rw [axisRotation_project, SpatialSimilarity.mat, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (T.R * Project x), T.ortho, mul_one]

private theorem axisRotation_det (R : VacancyRotation) :
    (axisRotation R.val).R.det = 1 := by
  have he : (axisRotation R.val).R = (vacancySpatialRotationMatrix R).val := by
    ext i j
    change R.val (axis j) i = vacancyFrameBasis.toBasis.toMatrix (R.val ∘ vacancyFrameBasis) i j
    rw [Module.Basis.toMatrix_apply]
    change R.val (axis j) i = R.val (EuclideanSpace.basisFun Axis ℝ j) i
    rw [EuclideanSpace.basisFun_apply]
    rfl
  rw [he]
  exact (Matrix.mem_specialOrthogonalGroup_iff.mp (vacancySpatialRotationMatrix R).property).2

private theorem crossMatrix_mulVec_eq (x y : Space3) :
    crossMatrix x *ᵥ (fun i => y i) = (fun i => x i) ⨯₃ (fun i => y i) := by
  funext i
  fin_cases i <;> simp [crossMatrix, Matrix.mulVec, dotProduct, cross_apply, Fin.sum_univ_three] <;> ring

private theorem crossMatrix_inner (x y z : Space3) :
    ⟪z, WithLp.toLp 2 (crossMatrix x *ᵥ (fun i => y i))⟫_ℝ =
      Matrix.det ![(fun i => z i), (fun i => x i), (fun i => y i)] := by
  rw [crossMatrix_mulVec_eq, ← triple_product_eq_det]
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]

private theorem crossMatrix_mulVec_rotate (R : VacancyRotation) (x y : Space3) :
    WithLp.toLp 2 (crossMatrix (R.val x) *ᵥ (fun i => R.val y i)) =
      R.val (WithLp.toLp 2 (crossMatrix x *ᵥ (fun i => y i))) := by
  let T := axisRotation R.val
  apply ext_inner_left ℝ
  intro t
  obtain ⟨z, rfl⟩ := R.val.surjective t
  rw [R.val.inner_map_map, crossMatrix_inner, crossMatrix_inner]
  let M : Mat3 := ![(fun i => z i), (fun i => x i), (fun i => y i)]
  have he : (![(fun i => R.val z i), (fun i => R.val x i), (fun i => R.val y i)] : Mat3) =
      M * T.Rᵀ := by
    ext i j
    fin_cases i
    · change R.val z j = ((fun i => z i) ᵥ* T.Rᵀ) j
      rw [vecMul_transpose, axisRotation_mulVec]
    · change R.val x j = ((fun i => x i) ᵥ* T.Rᵀ) j
      rw [vecMul_transpose, axisRotation_mulVec]
    · change R.val y j = ((fun i => y i) ᵥ* T.Rᵀ) j
      rw [vecMul_transpose, axisRotation_mulVec]
  rw [he, Matrix.det_mul, Matrix.det_transpose,
    show T.R.det = 1 from axisRotation_det R, mul_one]

/-- The actual antisymmetric curl matrix rotates by conjugation for proper rotations. -/
theorem entrance_crossMatrix_rotation (R : VacancyRotation) (x : Space3) :
    crossMatrix (R.val x) = (axisRotation R.val).mat (crossMatrix x) := by
  let T := axisRotation R.val
  have he : crossMatrix (R.val x) * T.R = T.R * crossMatrix x := by
    ext i j
    have h := congrArg (fun z : Space3 => z i) (crossMatrix_mulVec_rotate R x (axis j))
    change (crossMatrix (R.val x) *ᵥ (fun k => R.val (axis j) k)) i =
      R.val (WithLp.toLp 2 (crossMatrix x *ᵥ (fun k => axis j k))) i at h
    change (crossMatrix (R.val x) *ᵥ (fun k => R.val (axis j) k)) i = _
    rw [h, ← congrFun (axisRotation_mulVec R.val
      (WithLp.toLp 2 (crossMatrix x *ᵥ (fun k => axis j k)))) i]
    change (T.R *ᵥ (crossMatrix x *ᵥ (fun k => axis j k))) i = _
    rw [Matrix.mulVec_mulVec]
    change ((T.R * crossMatrix x) *ᵥ Pi.single j 1) i = _
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
  have ht := congrArg (· * T.Rᵀ) he
  rw [Matrix.mul_assoc, T.ortho', mul_one] at ht
  exact ht

theorem entrance_oddHarmonic_rotation (R : VacancyRotation) {Y : Function3}
    (hY : ContDiff ℝ 2 Y) (x : Space3) :
    oddHarmonic (Y ∘ R.val.symm) (R.val x) = (axisRotation R.val).mat (oddHarmonic Y x) := by
  let T := axisRotation R.val
  have hH : sphereHess (Y ∘ R.val.symm) (R.val x) = T.mat (sphereHess Y x) := by
    change TTproject (R.val x) (cartesianHessian (Y ∘ R.val.symm) (R.val x)) = _
    rw [entrance_cartesianHessian_rotation R.val hY, entrance_TTproject_rotation]
    rfl
  have hm : -(T.mat (crossMatrix x)) * T.mat (sphereHess Y x) =
      T.mat (-crossMatrix x * sphereHess Y x) := by
    change -((axisRotation R.val).mat (crossMatrix x)) *
      (axisRotation R.val).mat (sphereHess Y x) = _
    rw [Matrix.neg_mul, axisRotation_mat_mul, Matrix.neg_mul]
    simp only [SpatialSimilarity.mat, Matrix.mul_neg, Matrix.neg_mul, T]
  rw [oddHarmonic, oddHarmonic, entrance_crossMatrix_rotation, hH]
  change (-(T.mat (crossMatrix x)) * T.mat (sphereHess Y x)) +
    (-(T.mat (crossMatrix x)) * T.mat (sphereHess Y x))ᵀ = _
  rw [hm]
  simp only [SpatialSimilarity.mat, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc, T]

/-- The odd tangential curl is a vector under the same proper rotation. -/
theorem entrance_oddCurl_rotation (R : VacancyRotation) {Y : Function3}
    (hY : Differentiable ℝ Y) (x : Space3) :
    oddCurl (Y ∘ R.val.symm) (R.val x) = R.val (oddCurl Y x) := by
  have he (Z : Function3) (y : Space3) :
      oddCurl Z y = -WithLp.toLp 2 (crossMatrix y *ᵥ (fun i => sphereGradient Z y i)) := by
    unfold oddCurl
    rw [Matrix.neg_mulVec]
    rfl
  rw [he, he, entrance_sphereGradient_rotation R.val hY, crossMatrix_mulVec_rotate, map_neg]

end QG.Scalar.Records
