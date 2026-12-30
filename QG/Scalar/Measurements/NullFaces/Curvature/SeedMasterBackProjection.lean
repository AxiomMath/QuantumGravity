import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic

/-! Scalar and vector projections of one reconstructed physical harmonic. -/

noncomputable section

open MeasureTheory Metric Set Matrix QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Barriers
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint Harmonics ModeIndex angular
  readScalar sphereGradient oddCurl crossMatrix)
open scoped Classical ContDiff

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private project_mul_self project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem projection_mode_eq {j k : ModeIndex} :
    j.type = k.type ∧ j.degree = k.degree ∧ j.component.val = k.component.val ↔ j = k := by
  constructor
  · cases j with | mk s l i hj =>
    cases k with | mk t m i' hk =>
    rintro ⟨rfl,rfl,h⟩
    cases Fin.ext h
    rfl
  · rintro rfl
    exact ⟨rfl,rfl,rfl⟩

private theorem projection_scalar (H : Harmonics) (j k : ModeIndex) (a : ℝ)
    (F : Function3) (hF : ∀ n : Angle, F n.val = a * H.atMode j n.val) :
    readScalar H k F = a * (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) := by
  unfold readScalar
  rw [integral_congr_ae (.of_forall fun n : Angle => by rw [hF n,mul_assoc]), integral_const_mul]
  exact congrArg (a * ·) (H.orthogonal j.degree k.degree j.component k.component)

theorem metric_readScalar (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j k : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadScalar (P.realize hχ hz) H k (v.metric P H j).2 a =
      v.scalar a * (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) :=
  projection_scalar H j k _ _ fun n => (v.metric_reads P hχ hz H j ha
    (mem_sphere_zero_iff_norm.mp n.property)).1

theorem metric_readLapse (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j k : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadLapse (P.realize hχ hz) H k (v.metric P H j).1 a =
      v.lapse a * (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) :=
  projection_scalar H j k _ _ fun n => (v.metric_reads P hχ hz H j ha
    (mem_sphere_zero_iff_norm.mp n.property)).2.2.1

theorem metric_readClock (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j k : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadClock (P.realize hχ hz) H k (v.metric P H j).1 a =
      v.clock a * (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) :=
  projection_scalar H j k _ _ fun n => (v.metric_reads P hχ hz H j ha
    (mem_sphere_zero_iff_norm.mp n.property)).2.2.2.1

private theorem projection_gradient (H : Harmonics) (j k : ModeIndex) :
    (∫ n : Angle, ∑ i : Axis, sphereGradient (H.atMode j) n.val i *
      sphereGradient (H.atMode k) n.val i ∂solid) =
      angular k * (if j.degree = k.degree ∧ j.component.val = k.component.val then 1 else 0) := by
  have h (n : Angle) (i : Axis) := flatFaceSpherePartial_eq_gradient
    (H.atMode j) i (mem_sphere_zero_iff_norm.mp n.property)
  simp_rw [← h]
  refine (seedSphere_gradient_read (U := univ) isOpen_univ (subset_univ _) H k
    (f := H.atMode j) (H.smooth j.degree j.component 1).contDiffOn).trans ?_
  exact congrArg (angular k * ·) (H.orthogonal j.degree k.degree j.component k.component)

private theorem projection_gradient_curl (H : Harmonics) (j k : ModeIndex) :
    (∫ n : Angle, ∑ i : Axis, sphereGradient (H.atMode j) n.val i *
      oddCurl (H.atMode k) n.val i ∂solid) = 0 := by
  have h (n : Angle) (i : Axis) := flatFaceSpherePartial_eq_gradient
    (H.atMode j) i (mem_sphere_zero_iff_norm.mp n.property)
  simp_rw [← h]
  exact seedSphere_gradient_oddCurl (U := univ) isOpen_univ (subset_univ _)
    (H.smooth k.degree k.component 2) (H.smooth j.degree j.component 1).contDiffOn

private theorem projection_curl_pair (H : Harmonics) (j k : ModeIndex) (n : Angle) :
    (∑ i : Axis, oddCurl (H.atMode j) n.val i * oddCurl (H.atMode k) n.val i) =
      ∑ i : Axis, sphereGradient (H.atMode j) n.val i * sphereGradient (H.atMode k) n.val i := by
  let u : Axis → ℝ := fun i => sphereGradient (H.atMode j) n.val i
  let w : Axis → ℝ := fun i => sphereGradient (H.atMode k) n.val i
  let C := crossMatrix n.val
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hu : Project n.val *ᵥ u = u := by
    change Project n.val *ᵥ (Project n.val *ᵥ fun i => partialD (H.atMode j) i n.val) = _
    rw [Matrix.mulVec_mulVec, project_mul_self _ hn]
    rfl
  change ((-C) *ᵥ u) ⬝ᵥ ((-C) *ᵥ w) = u ⬝ᵥ w
  rw [dotProduct_mulVec, Matrix.vecMul_mulVec, transpose_neg, neg_mul_neg,
    crossMatrix_transpose_mul _ hn, ← Matrix.mulVec_transpose, project_transpose _ hn, hu]

private theorem metric_shift_integral (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) (G : Space3 → Space3) :
    (∫ n : Angle, ∑ i : Axis, seedSphereShift (P.realize hχ hz) (v.metric P H j).1 i
      (a,n.val) * G n.val i ∂solid) =
      (a.2^2 * v.shift a) * ∫ n : Angle, ∑ i : Axis,
        (if j.type = .odd then oddCurl (H.atMode j) n.val else sphereGradient (H.atMode j) n.val) i *
          G n.val i ∂solid := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  have h := (v.metric_reads P hχ hz H j ha (mem_sphere_zero_iff_norm.mp n.property)).2.2.2.2.1
  simp_rw [h, metricShift, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem projection_angular_pos {k : ModeIndex} (hk : 0 < k.degree) : 0 < angular k := by
  unfold angular
  have h : (0 : ℝ) < k.degree := by exact_mod_cast hk
  positivity

theorem metric_readShift (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) {j : ModeIndex} (k : ModeIndex)
    (hj : j.type ≠ .polar) {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadShift (P.realize hχ hz) H k (v.metric P H j).1 a =
      if (j.degree = k.degree ∧ j.component.val = k.component.val) ∧ j.type = .scalar ∧ 0 < k.degree
      then v.shift a else 0 := by
  unfold seedMasterReadShift seedSphereShiftRead
  rw [v.metric_shift_integral P hχ hz H j ha (sphereGradient (H.atMode k))]
  by_cases hOdd : j.type = .odd
  · rw [ite_eq_right (fun h => by simp [hOdd] at h)]
    simp only [ite_eq_left hOdd]
    simp_rw [mul_comm (oddCurl (H.atMode j) _ _)]
    rw [projection_gradient_curl, mul_zero, zero_div]
  · have hScalar : j.type = .scalar := by cases h : j.type <;> simp_all
    simp only [ite_eq_right hOdd]
    simp only [hScalar, true_and]
    rw [projection_gradient]
    by_cases hDeg : 0 < k.degree
    · have hAng := projection_angular_pos hDeg
      by_cases hMatch : j.degree = k.degree ∧ j.component.val = k.component.val
      · simp only [hDeg,hMatch,and_self,ite_true,mul_one]
        field_simp [hAng.ne', (show 0 < a.2 from ha.2.2).ne']
      · simp [hMatch]
    · have hZero : k.degree = 0 := Nat.eq_zero_of_not_pos hDeg
      simp [angular, hZero]

theorem metric_readOddShift (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex) {k : ModeIndex}
    (hk : k.type = .odd) {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch) :
    seedMasterReadOddShift (P.realize hχ hz) H k (v.metric P H j).1 a =
      if j = k then v.shift a else 0 := by
  unfold seedMasterReadOddShift seedSphereOddShiftRead
  rw [v.metric_shift_integral P hχ hz H j ha (oddCurl (H.atMode k))]
  by_cases hOdd : j.type = .odd
  · simp only [ite_eq_left hOdd, projection_curl_pair]
    rw [projection_gradient, ← projection_mode_eq, hOdd, hk]
    simp only [true_and]
    have hAng := projection_angular_pos (show 0 < k.degree from
      lt_of_lt_of_le (by decide : 0 < 2) (k.high (by simp [hk])))
    split_ifs <;> simp only [mul_one, mul_zero, zero_div]
    field_simp [hAng.ne', (show 0 < a.2 from ha.2.2).ne']
  · have hNe : j ≠ k := fun h => hOdd (h ▸ hk)
    rw [ite_eq_right hNe]
    simp only [ite_eq_right hOdd, projection_gradient_curl, mul_zero, zero_div]

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
