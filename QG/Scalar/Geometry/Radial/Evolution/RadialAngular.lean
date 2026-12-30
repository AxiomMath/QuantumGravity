import QG.Canonical.BlackHoles.FractionSymbol
import QG.Canonical.RadialFields
import QG.Geometry.Constraints.RotationAlgebra

/-! Angular curvature in the actual isotropic coordinates. -/

noncomputable section
open scoped InnerProductSpace Matrix
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol

private theorem extend_pair {u v : Space3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3, U (axis 0) = u ∧ U (axis 1) = v := by
  let S : Set Axis := {i | i ≠ 2}
  let w : Axis → Space3 := ![u,v,0]
  have hw : Orthonormal ℝ (S.domRestrict w) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    change i ≠ (2 : Axis) at hi
    change j ≠ (2 : Axis) at hj
    have hvu : ⟪v, u⟫_ℝ = 0 := (real_inner_comm u v).trans huv
    fin_cases i <;> fin_cases j <;>
      try simp_all [w, Set.domRestrict]
    exact hi rfl
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  let B := EuclideanSpace.basisFun Axis ℝ
  have hB (i : Axis) : B i = axis i := by simp [B, axis]
  refine ⟨B.equiv b (Equiv.refl Axis), ?_, ?_⟩
  · rw [← hB, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb 0 (by decide)]
    rfl
  · rw [← hB, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hb 1 (by decide)]
    rfl

private theorem pair_axis (P : Mat3) (i j : Axis) :
    CommonDevelopment.tensorPair P (axis i) (axis j) = P i j := by
  simp [CommonDevelopment.tensorPair, axis, PiLp.single_apply, mul_ite]

private theorem pair_eq_dot (P : Mat3) (u v : Space3) :
    CommonDevelopment.tensorPair P u v = dotProduct u (P *ᵥ v) := by
  simp [CommonDevelopment.tensorPair, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]

private theorem pair_rotate (T : SpatialSimilarity) (P : Mat3) (u v : Space3) :
    CommonDevelopment.tensorPair (T.mat P) (T.rotation u) (T.rotation v) =
      CommonDevelopment.tensorPair P u v := by
  rw [pair_eq_dot, pair_eq_dot]
  have hr (w : Space3) :
      (fun i : Axis => T.rotation w i) = T.vec (fun i : Axis => w i) := funext (T.rotation_vec w)
  change dotProduct (fun i : Axis => T.rotation u i)
    (T.mat P *ᵥ fun i : Axis => T.rotation v i) = _
  rw [hr, hr, T.mat_vec, T.vec_dot]

/-- An equivariant tensor has the same value on every unit angular direction
at a given positive isotropic radius. -/
theorem radial_tensor_angular (P : Metric3)
    (hP : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      P (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (P x))
    {ρ : ℝ} (hρ : 0 < ρ) {p v : Space3}
    (hp : ‖p‖ = ρ) (hv : ‖v‖ = 1) (hpv : ⟪p,v⟫_ℝ = 0) :
    CommonDevelopment.tensorPair (P p) v v = P (radialPoint ρ) 1 1 := by
  let u : Space3 := ρ⁻¹ • p
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖ρ⁻¹ • p‖ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
      hp, inv_mul_cancel₀ hρ.ne']
  have huv : ⟪u,v⟫_ℝ = 0 := by rw [show u = ρ⁻¹ • p from rfl, real_inner_smul_left, hpv, mul_zero]
  obtain ⟨U, hU₀, hU₁⟩ := extend_pair hu hv huv
  have hUp : U (radialPoint ρ) = p := by
    rw [radialPoint, map_smul, hU₀, show u = ρ⁻¹ • p from rfl, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul]
  rw [← hUp, ← hU₁, hP, pair_rotate, pair_axis]

private theorem conformal_volume {ψ : Function3} {x : Space3} (hp : 0 < ψ x) :
    Real.sqrt (Energy.conformalMetric ψ x).det = ψ x ^ 6 := by
  have hd : (Energy.conformalMetric ψ x).det = ((ψ x)^6)^2 := by
    rw [Energy.conformalMetric, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    ring
  rw [hd, Real.sqrt_sq (pow_nonneg hp.le 6)]

private theorem conformal_dot {ψ : Function3} (P : Mat3) (x : Space3) :
    dot3 (Energy.conformalMetric ψ x) P = ψ x ^ 4 * P.trace := by
  rw [dot3_trace, Energy.conformalMetric, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]

/-- The actual Cauchy curvature equals gamma times psi squared times P on
a positive conformal slice with trace-free spatial momentum P. -/
theorem conformal_curvature {c : Constants} {y : Amp} {a : Aux} {ψ : Function3}
    (hm : spatialMetric c y a = Energy.conformalMetric ψ) {x : Space3} (hp : 0 < ψ x)
    (ht : (spatialMomentum c y a x).trace = 0) :
    (CommonDevelopment.cauchyData c a y).curvature x =
      (c.gamma * ψ x ^ 2) • spatialMomentum c y a x := by
  change (c.gamma / Real.sqrt (spatialMetric c y a x).det) •
    (spatialMetric c y a x * spatialMomentum c y a x * spatialMetric c y a x -
      (dot3 (spatialMetric c y a x) (spatialMomentum c y a x) / 2) • spatialMetric c y a x) = _
  rw [hm, conformal_volume hp, conformal_dot, ht, mul_zero, zero_div, zero_smul, sub_zero]
  rw [Energy.conformalMetric, Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.mul_one,
    smul_smul, smul_smul]
  congr 1
  field_simp [hp.ne']

/-- Rotation covariance of the actual spatial momentum implies the angular
clause for the conformal Cauchy curvature. -/
theorem radial_angular_curvature {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hm : spatialMetric units (toEnergy units q) a =
      Energy.conformalMetric (fun x => ψ ‖x‖))
    (hp : ∀ x : Space3, 0 < ψ ‖x‖)
    (ht : ∀ x, (spatialMomentum units (toEnergy units q) a x).trace = 0)
    (hP : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) x,
      spatialMomentum units (toEnergy units q) a (U x) =
        (SpatialSimilarity.mk U 1 one_pos 0).mat (spatialMomentum units (toEnergy units q) a x))
    {ρ : ℝ} (hρ : 0 < ρ) {p v : Space3}
    (hpr : ‖p‖ = ρ) (hv : ‖v‖ = 1) (hpv : ⟪p,v⟫_ℝ = 0) :
    CommonDevelopment.tensorPair ((CommonDevelopment.cauchyData units a (toEnergy units q)).curvature p)
      v v = angularCurvature q a ρ := by
  let K := (CommonDevelopment.cauchyData units a (toEnergy units q)).curvature
  have hK (U : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) :
      K (U x) = (SpatialSimilarity.mk U 1 one_pos 0).mat (K x) := by
    change (CommonDevelopment.cauchyData units a (toEnergy units q)).curvature (U x) =
      (SpatialSimilarity.mk U 1 one_pos 0).mat
        ((CommonDevelopment.cauchyData units a (toEnergy units q)).curvature x)
    rw [conformal_curvature hm (hp (U x)) (ht (U x)), conformal_curvature hm (hp x) (ht x),
      hP, SpatialSimilarity.mat_smul, LinearIsometryEquiv.norm_map]
  exact radial_tensor_angular K hK hρ hpr hv hpv

end QG.Scalar.Geometry
