import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjectionShear
import QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular

/-! Parseval for the unscaled odd tensor harmonics. -/

noncomputable section

open MeasureTheory Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private tensorScale tensorHarmonic_of_rotated integrable_solid_continuous
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorNormalization
open private projection_tensor_den_pos projection_tensor_scale_pos
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackProjectionShear
open private dot3_finsetSum_left dot3_finsetSum_right mode_eq_iff
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular
open private oddEnergy_tensorWeight_smooth from QG.Scalar.Measurements.NullFaces.Flux.SeedOddEnergy

private theorem stationChange_tensor_scale (H : Harmonics) {m : ModeIndex}
    (hm : m.type = .odd) (n : Angle) :
    tensorHarmonic H m n.val = (-(tensorScale m) / 2) • oddHarmonic (H.atMode m) n.val := by
  rw [tensorHarmonic_of_rotated H m (by simp [hm])]
  have hSym := crossMatrix_ttproject_symm n.val (mem_sphere_zero_iff_norm.mp n.property) _
    (cartesianHessian_symm (H.smooth m.degree m.component 2) n.val)
  change (crossMatrix n.val * sphereHess (H.atMode m) n.val)ᵀ =
    crossMatrix n.val * sphereHess (H.atMode m) n.val at hSym
  rw [oddHarmonic, neg_mul, transpose_neg, hSym, ← two_smul ℝ, smul_neg, ← neg_smul, smul_smul]
  congr 1
  ring

private theorem stationChange_tensor_pair (H : Harmonics) {i j : ModeIndex}
    (hi : i.type = .odd) (hj : j.type = .odd) :
    (∫ n : Angle, dot3 (oddHarmonic (H.atMode i) n.val) (oddHarmonic (H.atMode j) n.val) ∂solid) =
      if i = j then 2 * angular i * (angular i - 2) else 0 := by
  have h := tensorHarmonic_orthogonal H i j (by simp [hi]) (by simp [hj])
  have hPoint (n : Angle) :
      dot3 (tensorHarmonic H i n.val) (tensorHarmonic H j n.val) =
        ((-(tensorScale i) / 2) * (-(tensorScale j) / 2)) *
          dot3 (oddHarmonic (H.atMode i) n.val) (oddHarmonic (H.atMode j) n.val) := by
    rw [stationChange_tensor_scale H hi n, stationChange_tensor_scale H hj n, dot3_scale]
  rw [integral_congr_ae (.of_forall hPoint), integral_const_mul] at h
  simp only [← mode_eq_iff] at h
  by_cases hij : i = j
  · subst j
    have hDen := projection_tensor_den_pos (i.high (by simp [hi]))
    have hScale : (-(tensorScale i) / 2) * (-(tensorScale i) / 2) =
        (2 * (angular i * (angular i - 2)))⁻¹ := by
      rw [← pow_two, div_pow, neg_sq, tensorScale,
        Real.sq_sqrt (div_nonneg (by norm_num) hDen.le)]
      field_simp [hDen.ne']
    rw [hScale, inv_mul_eq_div, ite_eq_left rfl] at h
    have hNum := (div_eq_iff (mul_ne_zero (by norm_num) hDen.ne')).mp h
    simpa only [ite_true, one_mul, mul_assoc] using hNum
  · rw [ite_eq_right hij] at h ⊢
    have hiScale := projection_tensor_scale_pos (i.high (by simp [hi]))
    have hjScale := projection_tensor_scale_pos (j.high (by simp [hj]))
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero
      (div_ne_zero (neg_ne_zero.mpr hiScale.ne') (by norm_num))
      (div_ne_zero (neg_ne_zero.mpr hjScale.ne') (by norm_num)))

/-- The unscaled odd tensor modes have diagonal norm squared
`2 * angular m * (angular m - 2)` for the original solid-angle measure. -/
theorem stationChange_tensor (H : Harmonics) (S : Finset ModeIndex)
    (hS : ∀ m ∈ S, m.type = .odd) (a : ModeIndex → ℝ) :
    (∫ n : Angle, ∑ i : Axis, ∑ j : Axis,
      (∑ m ∈ S, a m * oddHarmonic (H.atMode m) n.val i j)^2 ∂solid) =
      ∑ m ∈ S, 2 * angular m * (angular m - 2) * (a m)^2 := by
  let T (n : Angle) (m : ModeIndex) : Mat3 := a m • oddHarmonic (H.atMode m) n.val
  have hCont (m : ModeIndex) (i j : Axis) :
      Continuous fun n : Angle => oddHarmonic (H.atMode m) n.val i j :=
    continuous_iff_continuousAt.mpr fun n =>
      (oddEnergy_tensorWeight_smooth H m n i j).continuousAt.comp continuous_subtype_val.continuousAt
  have hInt (i j : ModeIndex) : Integrable (fun n => dot3 (T n i) (T n j)) solid := by
    apply integrable_solid_continuous
    simpa only [dot3, T, Matrix.smul_apply, smul_eq_mul] using
      (continuous_finsetSum Finset.univ fun v _ => continuous_finsetSum Finset.univ fun w _ =>
        (continuous_const.mul (hCont i v w)).mul (continuous_const.mul (hCont j v w)) :
        Continuous fun n : Angle => ∑ v : Axis, ∑ w : Axis,
          (a i * oddHarmonic (H.atMode i) n.val v w) *
          (a j * oddHarmonic (H.atMode j) n.val v w))
  calc
    _ = ∫ n : Angle, dot3 (∑ m ∈ S, T n m) (∑ m ∈ S, T n m) ∂solid := by
      simp only [dot3, T, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pow_two]
    _ = _ := by
      simp_rw [dot3_finsetSum_left, dot3_finsetSum_right]
      rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hInt i j))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum S (fun j _ => hInt i j)]
      have hGram (j : ModeIndex) (hj : j ∈ S) :
          (∫ n : Angle, dot3 (T n i) (T n j) ∂solid) =
            (a i * a j) * (if i = j then 2 * angular i * (angular i - 2) else 0) := by
        simp only [T, dot3_scale, integral_const_mul, stationChange_tensor_pair H (hS i hi) (hS j hj)]
      rw [Finset.sum_eq_single i]
      · rw [hGram i hi, ite_eq_left rfl]
        ring
      · intro j hj hji
        rw [hGram j hj, ite_eq_right (Ne.symm hji), mul_zero]
      · exact fun hn => (hn hi).elim

end QG.Scalar.Measurements.Stations
