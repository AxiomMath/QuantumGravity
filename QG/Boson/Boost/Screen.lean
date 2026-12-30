import QG.Boson.Boost.Geometry

/-! Isometry of the Euclidean null quotient in the spatial representatives. -/

noncomputable section
open QG.ScalarModel
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Boson

private def screenProjection (k : Space3) : Space3 →ₗ[ℝ] Space3 :=
  LinearMap.id - ((‖k‖ ^ 2)⁻¹ • (innerSL ℝ k).toLinearMap).smulRight k

private theorem screenProjection_apply (k x : Space3) :
    screenProjection k x = x - (⟪k, x⟫_ℝ / ‖k‖ ^ 2) • k := by
  simp [screenProjection, div_eq_mul_inv, mul_comm]

private theorem screenProjection_orthogonal {k : Space3} (hk : k ≠ 0) (x : Space3) :
    ⟪k, screenProjection k x⟫_ℝ = 0 := by
  rw [screenProjection_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

private theorem screenProjection_eq {k x : Space3} (h : ⟪k, x⟫_ℝ = 0) :
    screenProjection k x = x := by
  simp [screenProjection_apply, h]

private def nullRepresentative (k : Space3) : Four →ₗ[ℝ] Space3 :=
  LinearMap.snd ℝ ℝ Space3 -
    (‖k‖⁻¹ • LinearMap.fst ℝ ℝ Space3).smulRight k

private theorem nullRepresentative_apply (k : Space3) (y : Four) :
    nullRepresentative k y = y.2 - (y.1 / ‖k‖) • k := by
  simp [nullRepresentative, div_eq_mul_inv, mul_comm]

private theorem nullRepresentative_null {k : Space3} (hk : k ≠ 0) :
    nullRepresentative k (nullVec k) = 0 := by
  simp [nullRepresentative_apply, nullVec, norm_ne_zero_iff.mpr hk]

private theorem nullRepresentative_spatial (k x : Space3) :
    nullRepresentative k (0, x) = x := by simp [nullRepresentative_apply]

private theorem nullRepresentative_lift (k : Space3) (y : Four) (hk : k ≠ 0) :
    (0, nullRepresentative k y) = y - (y.1 / ‖k‖) • nullVec k := by
  apply Prod.ext
  · change 0 = y.1 - y.1 / ‖k‖ * ‖k‖
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hk), sub_self]
  · exact nullRepresentative_apply k y

private theorem minkowski_null_ortho {k : Space3} {y : Four}
    (h : minkowski (nullVec k) y = 0) : ⟪k, y.2⟫_ℝ = ‖k‖ * y.1 := by
  change -‖k‖ * y.1 + ⟪k, y.2⟫_ℝ = 0 at h
  linarith

private theorem nullRepresentative_orthogonal {k : Space3} {y : Four}
    (hy : minkowski (nullVec k) y = 0) : ⟪k, nullRepresentative k y⟫_ℝ = 0 := by
  rw [nullRepresentative_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    minkowski_null_ortho hy]
  field_simp
  ring

private theorem nullRepresentative_inner {k : Space3} (hk : k ≠ 0) {y z : Four}
    (hy : minkowski (nullVec k) y = 0) (hz : minkowski (nullVec k) z = 0) :
    ⟪nullRepresentative k y, nullRepresentative k z⟫_ℝ = minkowski y z := by
  rw [nullRepresentative_apply, inner_sub_left]
  rw [real_inner_smul_left, nullRepresentative_orthogonal hz, mul_zero, sub_zero]
  have hi : ⟪y.2, k⟫_ℝ = ‖k‖ * y.1 := by
    calc
      _ = ⟪k, y.2⟫_ℝ := real_inner_comm _ _
      _ = _ := minkowski_null_ortho hy
  rw [nullRepresentative_apply, inner_sub_right, real_inner_smul_right, hi, minkowski]
  field_simp [norm_ne_zero_iff.mpr hk]
  ring

private def screenLinear (A : Lorentz) (k : Space3) : Space3 →ₗ[ℝ] Space3 :=
  (nullRepresentative (momentumMap A k)).comp
    (A.L.toLinearMap.comp ((LinearMap.inr ℝ ℝ Space3).comp (screenProjection k)))

private theorem screenLinear_apply (A : Lorentz) (k x : Space3) :
    screenLinear A k x = nullRepresentative (momentumMap A k)
      (A.L (0, screenProjection k x)) := rfl

private theorem inner_axis_left (k : Space3) (j : Axis) : ⟪axis j, k⟫_ℝ = k j := by
  simp [axis, EuclideanSpace.inner_single_left]

private theorem inner_axis_right (k : Space3) (j : Axis) : ⟪k, axis j⟫_ℝ = k j := by
  rw [real_inner_comm, inner_axis_left]

private theorem inner_coords (x y : Space3) : ⟪x, y⟫_ℝ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem axis_coord (i j : Axis) : axis j i = if i = j then 1 else 0 := by
  simp [axis, PiLp.single_apply]

private theorem screenLinear_axis (A : Lorentz) (k : Space3) (j : Axis) :
    screenLinear A k (axis j) = screenMap A k j := by
  rw [screenLinear_apply, screenProjection_apply, inner_axis_right, nullRepresentative_apply]
  rw [← momentum_time_eq A k]
  rfl

private theorem screenLinear_null_ortho (A : Lorentz) {k : Space3} (hk : k ≠ 0)
    (x : Space3) :
    minkowski (nullVec (momentumMap A k)) (A.L (0, screenProjection k x)) = 0 := by
  rw [← momentum_null, A.metric]
  simpa [minkowski, nullVec] using screenProjection_orthogonal hk x

private theorem screenLinear_orthogonal (A : Lorentz) {k : Space3} (hk : k ≠ 0) (x : Space3) :
    ⟪momentumMap A k, screenLinear A k x⟫_ℝ = 0 :=
  nullRepresentative_orthogonal (screenLinear_null_ortho A hk x)

private theorem screenLinear_inner (A : Lorentz) {k : Space3} (hk : k ≠ 0) (x y : Space3) :
    ⟪screenLinear A k x, screenLinear A k y⟫_ℝ = ⟪x, screenProjection k y⟫_ℝ := by
  rw [screenLinear_apply, screenLinear_apply,
    nullRepresentative_inner (momentum_ne_zero A hk) (screenLinear_null_ortho A hk x)
      (screenLinear_null_ortho A hk y), A.metric]
  simp only [minkowski, neg_zero, zero_mul, zero_add]
  rw [screenProjection_apply k x, inner_sub_left, real_inner_smul_left,
    screenProjection_orthogonal hk y, mul_zero, sub_zero]

private theorem screenLinear_inverse (A : Lorentz) {k : Space3} (hk : k ≠ 0) (x : Space3) :
    screenLinear (inverseBoost A) (momentumMap A k) (screenLinear A k x) =
      screenProjection k x := by
  rw [screenLinear_apply, momentum_inverse, screenProjection_eq (screenLinear_orthogonal A hk x),
    screenLinear_apply, nullRepresentative_lift _ _ (momentum_ne_zero A hk)]
  change nullRepresentative k (A.L.symm
    (A.L (0, screenProjection k x) -
      ((A.L (0, screenProjection k x)).1 / ‖momentumMap A k‖) •
        nullVec (momentumMap A k))) = _
  rw [← momentum_null, map_sub, map_smul, A.L.symm_apply_apply, A.L.symm_apply_apply,
    map_sub, map_smul, nullRepresentative_null hk, smul_zero, sub_zero,
    nullRepresentative_spatial]

theorem screenMap_orthogonal (A : Lorentz) {k : Space3} (hk : k ≠ 0) (r : Axis) :
    (∑ i, momentumMap A k i * screenMap A k r i) = 0 := by
  rw [← inner_coords, ← screenLinear_axis]
  exact screenLinear_orthogonal A hk _

theorem screenMap_gram (A : Lorentz) {k : Space3} (hk : k ≠ 0) (r s : Axis) :
    (∑ i, screenMap A k r i * screenMap A k s i) =
      (if r = s then 1 else 0) - k r * k s / ‖k‖ ^ 2 := by
  rw [← inner_coords, ← screenLinear_axis, ← screenLinear_axis, screenLinear_inner A hk,
    screenProjection_apply, inner_sub_right, real_inner_smul_right, inner_axis_right,
    inner_axis_right, inner_axis_left, axis_coord]
  by_cases hrs : r = s <;> simp [hrs, eq_comm] <;> ring

private theorem axis_expansion (x : Space3) : (∑ i, x i • axis i) = x := by
  ext j
  change (∑ i, x i • axis i) j = x j
  simp [axis_coord, WithLp.ofLp_sum, Finset.sum_apply, mul_ite]

theorem screenMap_inverse (A : Lorentz) {k : Space3} (hk : k ≠ 0) (r i : Axis) :
    (∑ j, screenMap A k r j * screenMap (inverseBoost A) (momentumMap A k) j i) =
      (if i = r then 1 else 0) - k r * k i / ‖k‖ ^ 2 := by
  have h := screenLinear_inverse A hk (axis r)
  conv at h => lhs; arg 2; rw [← axis_expansion (screenLinear A k (axis r))]
  have hi := congrArg (fun x : Space3 => x i) h
  simpa [screenProjection_apply, axis_coord, inner_axis_right, map_sum, map_smul,
    WithLp.ofLp_sum, Finset.sum_apply, ← screenLinear_axis, div_mul_eq_mul_div] using hi

theorem measurable_screenMap (A : Lorentz) (r i : Axis) :
    Measurable (fun k : Space3 => screenMap A k r i) := by
  have hcoord : ∀ j : Axis, Continuous (fun k : Space3 => k j) :=
    fun j => PiLp.continuous_apply (p := 2) _ j
  have hproj : Measurable (fun k : Space3 => axis r - (k r / ‖k‖ ^ 2) • k) :=
    measurable_const.sub (((hcoord r).measurable.div (continuous_norm.measurable.pow_const 2)).smul
      measurable_id)
  have hy : Measurable (fun k : Space3 => A.L (0, axis r - (k r / ‖k‖ ^ 2) • k)) :=
    A.L.toContinuousLinearEquiv.continuous.measurable.comp (measurable_const.prodMk hproj)
  have hp : Measurable (fun k : Space3 => A.L (nullVec k)) :=
    (A.L.toContinuousLinearEquiv.continuous.comp (continuous_norm.prodMk continuous_id)).measurable
  exact (hcoord i).measurable.comp (hy.snd.sub ((hy.fst.div hp.fst).smul hp.snd))

/-- Removing the time component at the intermediate null momentum
only changes the lift by a null multiple, killed at the next screen. -/
private theorem screenLinear_compose (A B : Lorentz) {k : Space3} (hk : k ≠ 0) (x : Space3) :
    screenLinear A (momentumMap B k) (screenLinear B k x) =
      screenLinear (composeBoost A B) k x := by
  have hb := momentum_ne_zero B hk
  rw [screenLinear_apply, screenProjection_eq (screenLinear_orthogonal B hk x),
    screenLinear_apply, nullRepresentative_lift _ _ hb, map_sub, map_smul, momentum_null A,
    map_sub, map_smul, nullRepresentative_null (momentum_ne_zero A hb), smul_zero, sub_zero,
    screenLinear_apply, momentum_compose]
  rfl

theorem screenMap_compose (A B : Lorentz) {k : Space3} (hk : k ≠ 0) (r i : Axis) :
    (∑ j, screenMap B k r j * screenMap A (momentumMap B k) j i) =
      screenMap (composeBoost A B) k r i := by
  have h := screenLinear_compose A B hk (axis r)
  conv at h => lhs; arg 2; rw [← axis_expansion (screenLinear B k (axis r))]
  have hi := congrArg (fun x : Space3 => x i) h
  simpa [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, ← screenLinear_axis] using hi

end QG.Boson
