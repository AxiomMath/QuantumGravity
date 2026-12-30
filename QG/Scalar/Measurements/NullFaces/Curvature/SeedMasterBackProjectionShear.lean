import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicRead
import QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization

/-! Even shear projection of one reconstructed physical harmonic. -/

noncomputable section

open MeasureTheory Metric Set Matrix QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular
  sphereHess oddHarmonic tensorHarmonic crossMatrix)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private tensorScale tensorHarmonic_of_polar tensorHarmonic_of_rotated
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private seedMasterEven_angular_ge from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterEven

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private def projection_polar (j : ModeIndex) (hj : 2 ≤ j.degree) : ModeIndex :=
  ⟨.polar, j.degree, j.component, fun _ => hj⟩

private theorem projection_tensor_den_pos {j : ModeIndex} (hj : 2 ≤ j.degree) :
    0 < angular j * (angular j - 2) := by
  have h := seedMasterEven_angular_ge hj
  exact mul_pos (by linarith) (by linarith)

private theorem projection_tensor_scale_pos {j : ModeIndex} (hj : 2 ≤ j.degree) :
    0 < tensorScale j :=
  Real.sqrt_pos.2 (div_pos (by norm_num) (projection_tensor_den_pos hj))

private theorem projection_even_pair (H : Harmonics) (j k : ModeIndex) (hk : 2 ≤ k.degree) :
    (∫ n : Angle, dot3 (sphereHess (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) ∂solid) =
      (angular k * (angular k - 2) / 2) *
        (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) := by
  by_cases hj : 2 ≤ j.degree
  · let J := projection_polar j hj
    let K := projection_polar k hk
    have h := tensorHarmonic_orthogonal H J K (show (.polar : QG.ScalarModel.Null.Species) ≠ .scalar from by decide)
      (show (.polar : QG.ScalarModel.Null.Species) ≠ .scalar from by decide)
    have hPoint (n : Angle) :
        dot3 (tensorHarmonic H J n.val) (tensorHarmonic H K n.val) =
          (tensorScale j * tensorScale k) *
            dot3 (sphereHess (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) := by
      rw [tensorHarmonic_of_polar H J rfl, tensorHarmonic_of_polar H K rfl, dot3_scale]
      rfl
    rw [integral_congr_ae (.of_forall hPoint), integral_const_mul] at h
    change (tensorScale j * tensorScale k) * (∫ n : Angle, dot3 (sphereHess (H.atMode j) n.val)
      (sphereHess (H.atMode k) n.val) ∂solid) =
      (if (.polar : QG.ScalarModel.Null.Species) = .polar ∧ j.degree = k.degree ∧
        j.component.val = k.component.val then 1 else 0) at h
    simp only [true_and, eq_self] at h
    by_cases hMatch : j.degree = k.degree ∧ j.component.val = k.component.val
    · have hScale : tensorScale j = tensorScale k := by simp [tensorScale, angular, hMatch.1]
      have hDen := projection_tensor_den_pos hk
      rw [hScale, ← pow_two, tensorScale, Real.sq_sqrt (div_nonneg (by norm_num) hDen.le),
        ite_eq_left hMatch] at h
      rw [ite_eq_left hMatch, mul_one]
      rw [div_mul_eq_mul_div] at h
      have hNum := (div_eq_iff hDen.ne').mp h
      rw [one_mul] at hNum
      exact (eq_div_iff (by norm_num)).2 ((mul_comm _ _).trans hNum)
    · rw [ite_eq_right hMatch] at h ⊢
      rw [mul_zero]
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (projection_tensor_scale_pos hj).ne' (projection_tensor_scale_pos hk).ne')
  · have hMatch : ¬(j.degree = k.degree ∧ j.component.val = k.component.val) :=
      fun h => hj (h.1 ▸ hk)
    simp [seedSphere_low_hess H j (Nat.lt_of_not_ge hj), dot3, hMatch]

private theorem projection_odd_pair (H : Harmonics) {j : ModeIndex} (k : ModeIndex)
    (hj : j.type = .odd) (hk : 2 ≤ k.degree) :
    (∫ n : Angle, dot3 (oddHarmonic (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) ∂solid) = 0 := by
  let K := projection_polar k hk
  have h := tensorHarmonic_orthogonal H j K (by simp [hj]) (show (.polar : QG.ScalarModel.Null.Species) ≠ .scalar from by decide)
  have hPolar : j.type ≠ .polar := by simp [hj]
  have hType : ¬(j.type = K.type ∧ j.degree = K.degree ∧ j.component.val = K.component.val) :=
    fun h => hPolar h.1
  have hOdd (n : Angle) :
      tensorHarmonic H j n.val = (-(tensorScale j) / 2) • oddHarmonic (H.atMode j) n.val := by
    rw [tensorHarmonic_of_rotated H j hPolar]
    have hSym := crossMatrix_ttproject_symm n.val (mem_sphere_zero_iff_norm.mp n.property) _
      (cartesianHessian_symm (H.smooth j.degree j.component 2) n.val)
    change (crossMatrix n.val * sphereHess (H.atMode j) n.val)ᵀ =
      crossMatrix n.val * sphereHess (H.atMode j) n.val at hSym
    rw [oddHarmonic, neg_mul, transpose_neg, hSym, ← two_smul ℝ, smul_neg, ← neg_smul, smul_smul]
    congr 1
    ring
  have hPoint (n : Angle) :
      dot3 (tensorHarmonic H j n.val) (tensorHarmonic H K n.val) =
        ((-(tensorScale j) / 2) * tensorScale k) *
          dot3 (oddHarmonic (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) := by
    rw [hOdd n, tensorHarmonic_of_polar H K rfl, dot3_scale]
    rfl
  rw [integral_congr_ae (.of_forall hPoint), integral_const_mul, ite_eq_right hType] at h
  have hJ := projection_tensor_scale_pos (j.high (by simp [hj]))
  have hK := projection_tensor_scale_pos hk
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero
    (div_ne_zero (neg_ne_zero.mpr hJ.ne') (by norm_num)) hK.ne')

theorem metric_readShear (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) {j : ModeIndex} (k : ModeIndex)
    (hj : j.type ≠ .polar) {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadShear (P.realize hχ hz) H k (v.metric P H j).1 a =
      if (j.degree = k.degree ∧ j.component.val = k.component.val) ∧ j.type = .scalar ∧ 2 ≤ k.degree
      then v.shear a else 0 := by
  unfold seedMasterReadShear
  by_cases hk : 2 ≤ k.degree
  · have hBlock (n : Angle) := (v.metric_reads P hχ hz H j ha
      (mem_sphere_zero_iff_norm.mp n.property)).2.2.2.2.2.1
    simp_rw [hBlock, metricScreen]
    by_cases hOdd : j.type = .odd
    · rw [ite_eq_right (fun h => by simp [hOdd] at h)]
      simp only [ite_eq_left hOdd]
      have hPoint (n : Angle) :
          dot3 (v.shear a • oddHarmonic (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) =
            v.shear a * dot3 (oddHarmonic (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) := by
        simpa only [one_smul, mul_one] using dot3_scale (v.shear a) 1
          (oddHarmonic (H.atMode j) n.val) (sphereHess (H.atMode k) n.val)
      rw [integral_congr_ae (.of_forall hPoint), integral_const_mul, projection_odd_pair H k hOdd hk,
        mul_zero, zero_div]
    · have hScalar : j.type = .scalar := by cases h : j.type <;> simp_all
      simp only [ite_eq_right hOdd]
      simp only [hScalar, hk, and_self, and_true]
      have hPoint (n : Angle) :
          dot3 ((2 * v.shear a) • sphereHess (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) =
            (2 * v.shear a) * dot3 (sphereHess (H.atMode j) n.val) (sphereHess (H.atMode k) n.val) := by
        simpa only [one_smul, mul_one] using dot3_scale (2 * v.shear a) 1
          (sphereHess (H.atMode j) n.val) (sphereHess (H.atMode k) n.val)
      rw [integral_congr_ae (.of_forall hPoint), integral_const_mul, projection_even_pair H j k hk]
      by_cases hMatch : j.degree = k.degree ∧ j.component.val = k.component.val
      · simp only [ite_eq_left hMatch, mul_one]
        apply (div_eq_iff (projection_tensor_den_pos hk).ne').2
        ring
      · simp [hMatch]
  · have hDen : angular k * (angular k - 2) = 0 := by
      have h : k.degree < 2 := Nat.lt_of_not_ge hk
      interval_cases h' : k.degree <;> norm_num [angular, h']
    simp [hk,hDen]

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
