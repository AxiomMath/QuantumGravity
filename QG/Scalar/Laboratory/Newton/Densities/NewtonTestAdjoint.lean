import QG.Scalar.Laboratory.Newton.Densities.NewtonScreenLow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinLocalizationAdjoint

/-! The weak adjoint of screened position multiplication preserves the test bound. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private weakHilbert_mem from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPullback
open private positionMultiply_norm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct
open private centerMultiply_eq_vectorRealMul vectorRealMul_inner from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeightTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- Exchanging the two Fourier tapers realizes the weak adjoint with the same
scaled bound as screened multiplication. -/
theorem newton_test_adjoint {u S A B : ℝ} (hS : 0 < S) {f θ θ' : Space3 → ℝ}
    (hf : trialEinsteinMultiplierBound f B)
    (hScaled : ∀ a, |f a| ≤ B ∧ ‖fderiv ℝ f a‖ ≤ B * S ∧
      ‖fderiv ℝ (fderiv ℝ f) a‖ ≤ B * S ^ 2)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, |θ' k| ≤ 1)
    (K : E →L[ℝ] E)
    (hK : ∀ x : E, weakHilbert (K x) = hilbertFreeSpace.starProjection
      ((trialEinsteinTaperedPosition hθ' hθ'₁).adjoint
        (trialEinsteinCenterMultiply f (trialEinsteinTaperedPosition hθ hθ₁ (weakHilbert x)))))
    {z : E} (hz : NewtonTestBound u S A z) :
    ∃ w : E, (∀ x, trialWeakPhasePair (K x) z = trialWeakPhasePair x w) ∧
      NewtonTestBound u S (13 * B * A) w := by
  obtain ⟨K', hK'⟩ := trialEinsteinScreenedPositionMap hf hθ' hθ'₁ hθ hθ₁
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf.2.2 0).1
  refine ⟨K' z, ?_, ?_, ?_⟩
  · intro x
    change 2 * ⟪weakHilbert (K x), weakHilbert z⟫_ℝ = 2 * ⟪weakHilbert x, weakHilbert (K' z)⟫_ℝ
    rw [hK x, (hK' z).1, hilbertFreeSpace.inner_starProjection_left_eq_right,
      hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem z),
      ← hilbertFreeSpace.inner_starProjection_left_eq_right,
      hilbertFreeSpace.starProjection_eq_self_iff.mpr (weakHilbert_mem x),
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    simp only [centerMultiply_eq_vectorRealMul hf, vectorRealMul_inner]
  · let U := trialEinsteinTaperedPosition hθ' hθ'₁
    let T := trialEinsteinTaperedPosition hθ hθ₁
    let p := U (weakHilbert z)
    let q := trialEinsteinCenterMultiply f p
    have hU : ‖p‖ ≤ weakNorm z := (U.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (trialEinsteinTaperedPosition_norm hθ' hθ'₁))
    have hT : ‖T.adjoint‖ ≤ 1 :=
      (ContinuousLinearMap.adjoint.norm_map T).trans_le (trialEinsteinTaperedPosition_norm hθ hθ₁)
    have hContract : weakNorm (K' z) ≤ ‖q‖ := by
      unfold weakNorm
      rw [(hK' z).1]
      exact (hilbertFreeSpace.norm_starProjection_apply_le _).trans
        ((T.adjoint.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) hT))
    calc
      weakNorm (K' z) ≤ ‖q‖ := hContract
      _ ≤ B * ‖p‖ := positionMultiply_norm hf p
      _ ≤ B * weakNorm z := mul_le_mul_of_nonneg_left hU hB
      _ ≤ (13 * B) * weakNorm z := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (13 * B) * (u / S * A) := mul_le_mul_of_nonneg_left hz.1 (by positivity)
      _ = u / S * (13 * B * A) := by ring
  · exact (newton_scaled_screen hS hB hf.1 hf.2.1 hScaled hθ' hθ'₁ hθ hθ₁ (hK' z).1).trans
      (mul_le_mul_of_nonneg_left hz.2 (by positivity))

end QG.Scalar.Laboratory
