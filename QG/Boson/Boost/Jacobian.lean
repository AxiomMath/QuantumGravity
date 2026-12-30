import QG.Boson.Boost.Geometry
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Lift the derivative by determinant-one shears. The time block is
|k|/|Λk|, so the spatial determinant is |Λk|/|k|. -/

noncomputable section
open QG.ScalarModel MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace QG.Boson

private def normalForm (k : Space3) : Space3 →L[ℝ] ℝ :=
  ‖k‖⁻¹ • innerSL ℝ k

private theorem normalForm_apply (k x : Space3) : normalForm k x = ⟪k, x⟫_ℝ / ‖k‖ := by
  simp [normalForm, div_eq_mul_inv, mul_comm]

private def tangentLift (k : Space3) : Space3 →L[ℝ] Four :=
  (normalForm k).prod (ContinuousLinearMap.id ℝ Space3)

def momentumDerivative (A : Lorentz) (k : Space3) : Space3 →L[ℝ] Space3 :=
  (ContinuousLinearMap.snd ℝ ℝ Space3).comp
    (A.L.toContinuousLinearEquiv.toContinuousLinearMap.comp (tangentLift k))

theorem hasFDerivAt_momentum (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    HasFDerivAt (momentumMap A) (momentumDerivative A k) k := by
  have hn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  have hnorm : HasFDerivAt (fun x : Space3 => ‖x‖) (normalForm k) k := by
    have h := (hasStrictFDerivAt_norm_sq k).hasFDerivAt.sqrt (pow_ne_zero _ hn)
    convert h using 1
    · ext x
      exact (Real.sqrt_sq (norm_nonneg x)).symm
    · ext x
      simp only [normalForm, smul_apply, smul_eq_mul,
        Real.sqrt_sq (norm_nonneg k)]
      field_simp
      ring
  exact ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt.comp k
    (A.L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp k
      (hnorm.prodMk (hasFDerivAt_id k))))

private def inShear (k : Space3) : Four →ₗ[ℝ] Four :=
  ((LinearMap.fst ℝ ℝ Space3) + (normalForm k).toLinearMap.comp
    (LinearMap.snd ℝ ℝ Space3)).prod (LinearMap.snd ℝ ℝ Space3)

private def outShear (k : Space3) : Four →ₗ[ℝ] Four :=
  ((LinearMap.fst ℝ ℝ Space3) - (normalForm k).toLinearMap.comp
    (LinearMap.snd ℝ ℝ Space3)).prod (LinearMap.snd ℝ ℝ Space3)

private def timeBasis : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ

private def spaceBasis : Module.Basis Axis ℝ Space3 :=
  (EuclideanSpace.basisFun Axis ℝ).toBasis

private theorem prod_toBlocks (T : Four →ₗ[ℝ] Four) :
    LinearMap.toMatrix (timeBasis.prod spaceBasis) (timeBasis.prod spaceBasis) T =
      Matrix.fromBlocks
        (LinearMap.toMatrix timeBasis timeBasis
          ((LinearMap.fst ℝ ℝ Space3).comp (T.comp (LinearMap.inl ℝ ℝ Space3))))
        (LinearMap.toMatrix spaceBasis timeBasis
          ((LinearMap.fst ℝ ℝ Space3).comp (T.comp (LinearMap.inr ℝ ℝ Space3))))
        (LinearMap.toMatrix timeBasis spaceBasis
          ((LinearMap.snd ℝ ℝ Space3).comp (T.comp (LinearMap.inl ℝ ℝ Space3))))
        (LinearMap.toMatrix spaceBasis spaceBasis
          ((LinearMap.snd ℝ ℝ Space3).comp (T.comp (LinearMap.inr ℝ ℝ Space3)))) := by
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply]

private theorem shear_det (l : Space3 →ₗ[ℝ] ℝ) :
    LinearMap.det (((LinearMap.fst ℝ ℝ Space3) + l.comp
      (LinearMap.snd ℝ ℝ Space3)).prod (LinearMap.snd ℝ ℝ Space3)) = 1 := by
  rw [← LinearMap.det_toMatrix (timeBasis.prod spaceBasis), prod_toBlocks]
  have hl : (LinearMap.snd ℝ ℝ Space3).comp
    ((((LinearMap.fst ℝ ℝ Space3) + l.comp (LinearMap.snd ℝ ℝ Space3)).prod
      (LinearMap.snd ℝ ℝ Space3)).comp (LinearMap.inl ℝ ℝ Space3)) = 0 := by
    ext x
    rfl
  rw [hl, map_zero, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_ring]
  have hright : (LinearMap.snd ℝ ℝ Space3).comp
    ((((LinearMap.fst ℝ ℝ Space3) + l.comp (LinearMap.snd ℝ ℝ Space3)).prod
      (LinearMap.snd ℝ ℝ Space3)).comp (LinearMap.inr ℝ ℝ Space3)) = LinearMap.id := by
    ext1 x
    rfl
  simp [hright]

private theorem inShear_det (k : Space3) : (inShear k).det = 1 := shear_det _

private theorem outShear_det (k : Space3) : (outShear k).det = 1 := by
  simpa only [outShear, sub_eq_add_neg, LinearMap.neg_comp] using
    shear_det (-(normalForm k).toLinearMap)

private theorem time_residual (A : Lorentz) {k : Space3} (hk : k ≠ 0) (x : Four) :
    (A.L x).1 - normalForm (momentumMap A k) (A.L x).2 =
      (‖k‖ / ‖momentumMap A k‖) * (x.1 - normalForm k x.2) := by
  have h := A.metric (nullVec k) x
  rw [momentum_null] at h
  simp only [minkowski, nullVec, normalForm_apply] at *
  field_simp [norm_ne_zero_iff.mpr hk, norm_ne_zero_iff.mpr (momentum_ne_zero A hk)]
  linear_combination -h

theorem momentumDerivative_det (A : Lorentz) {k : Space3} (hk : k ≠ 0) :
    (momentumDerivative A k).det = ‖momentumMap A k‖ / ‖k‖ := by
  let T := (outShear (momentumMap A k)).comp
    (A.L.toLinearMap.comp (inShear k))
  have hd : T.det = 1 := by
    dsimp only [T]
    simp only [LinearMap.det_comp, inShear_det, outShear_det, A.proper, mul_one]
  have ht (x : Four) : (T x).1 = (‖k‖ / ‖momentumMap A k‖) * x.1 := by
    change (A.L (inShear k x)).1 - normalForm (momentumMap A k) (A.L (inShear k x)).2 = _
    rw [time_residual A hk]
    change (‖k‖ / ‖momentumMap A k‖) *
      (x.1 + normalForm k x.2 - normalForm k x.2) = _
    ring
  have hzero :
      (LinearMap.fst ℝ ℝ Space3).comp (T.comp (LinearMap.inr ℝ ℝ Space3)) = 0 := by
    ext x
    change (T (0, x)).1 = 0
    rw [ht]
    exact mul_zero _
  have hspace :
      (LinearMap.snd ℝ ℝ Space3).comp (T.comp (LinearMap.inr ℝ ℝ Space3)) =
        (momentumDerivative A k).toLinearMap := by
    ext1 x
    change (A.L (0 + normalForm k x, x)).2 = (A.L (normalForm k x, x)).2
    rw [zero_add]
  rw [← LinearMap.det_toMatrix (timeBasis.prod spaceBasis), prod_toBlocks, hzero,
    map_zero, Matrix.det_fromBlocks_zero₁₂, LinearMap.det_toMatrix,
    LinearMap.det_toMatrix, LinearMap.det_ring, hspace] at hd
  change (T (1, 0)).1 * (momentumDerivative A k).det = 1 at hd
  rw [ht] at hd
  change (‖k‖ / ‖momentumMap A k‖) * 1 * (momentumDerivative A k).det = 1 at hd
  have hn := norm_ne_zero_iff.mpr hk
  have hm := norm_ne_zero_iff.mpr (momentum_ne_zero A hk)
  field_simp [hm] at hd
  apply (eq_div_iff hn).2
  linarith

theorem ae_momentum_ne_zero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := by
  exact ae_iff.mpr (by simp)

private def puncturedMomentum : Set Space3 := {0}ᶜ

private theorem measurable_puncturedMomentum : MeasurableSet puncturedMomentum :=
  (measurableSet_singleton _).compl

private theorem restrict_puncturedMomentum :
    (volume : Measure Space3).restrict puncturedMomentum = volume :=
  Measure.restrict_eq_self_of_ae_mem ae_momentum_ne_zero

private theorem image_puncturedMomentum (A : Lorentz) :
    momentumMap A '' puncturedMomentum = puncturedMomentum := by
  ext k
  change (∃ x, x ≠ 0 ∧ momentumMap A x = k) ↔ k ≠ 0
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact momentum_ne_zero A hx
  · intro hk
    exact ⟨momentumMap (inverseBoost A) k, momentum_ne_zero _ hk,
      momentum_inverse_right A k⟩

theorem lintegral_momentum_substitution (A : Lorentz) (g : Space3 → ℝ≥0∞) :
    (∫⁻ k, g k) =
      ∫⁻ k, ENNReal.ofReal (‖momentumMap A k‖ / ‖k‖) * g (momentumMap A k) := by
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Space3)
    measurable_puncturedMomentum
    (fun k hk => (hasFDerivAt_momentum A (show k ≠ 0 from hk)).hasFDerivWithinAt)
    (momentumMap_injective A).injOn g
  rw [image_puncturedMomentum, restrict_puncturedMomentum] at h
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [ae_momentum_ne_zero] with k hk
  rw [momentumDerivative_det A hk, abs_of_nonneg (by positivity)]

theorem integral_momentum_substitution (A : Lorentz) (g : Space3 → ℂ) :
    (∫ k, g k) = ∫ k, (‖momentumMap A k‖ / ‖k‖) • g (momentumMap A k) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Space3)
    measurable_puncturedMomentum
    (fun k hk => (hasFDerivAt_momentum A (show k ≠ 0 from hk)).hasFDerivWithinAt)
    (momentumMap_injective A).injOn g
  rw [image_puncturedMomentum, restrict_puncturedMomentum] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [ae_momentum_ne_zero] with k hk
  rw [momentumDerivative_det A hk, abs_of_nonneg (by positivity)]

theorem integrable_momentum_substitution_iff (A : Lorentz) (g : Space3 → ℝ) :
    Integrable g volume ↔
      Integrable (fun k => (‖momentumMap A k‖ / ‖k‖) * g (momentumMap A k)) volume := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure Space3) measurable_puncturedMomentum
    (fun k hk => (hasFDerivAt_momentum A (show k ≠ 0 from hk)).hasFDerivWithinAt)
    (momentumMap_injective A).injOn g
  rw [image_puncturedMomentum] at h
  simp only [IntegrableOn, restrict_puncturedMomentum] at h
  rw [h]
  apply integrable_congr
  filter_upwards [ae_momentum_ne_zero] with k hk
  rw [momentumDerivative_det A hk, abs_of_nonneg (by positivity), smul_eq_mul]

theorem momentum_quasiMeasurePreserving (A : Lorentz) :
    Measure.QuasiMeasurePreserving (momentumMap A) volume volume := by
  let hm := (continuous_momentumMap A).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hnull
  rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hs.preimage hm)]
  rw [lintegral_momentum_substitution (inverseBoost A)]
  have hAE : ∀ᵐ k : Space3 ∂volume, k ∉ s := ae_iff.mpr (by simpa using hnull)
  calc
    _ = ∫⁻ _ : Space3, 0 := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with k hk
      have hk' : momentumMap (inverseBoost A) k ∉ momentumMap A ⁻¹' s := by
        change momentumMap A (momentumMap (inverseBoost A) k) ∉ s
        rwa [momentum_inverse_right]
      rw [Set.indicator_of_notMem hk', mul_zero]
    _ = 0 := lintegral_zero

end QG.Boson
