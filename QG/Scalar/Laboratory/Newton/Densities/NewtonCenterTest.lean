import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition

/-! Integrability of the wave terms in the low center test. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakHilbert weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {η θ θ' : Space3 → ℝ} {ℓ R : ℝ}
  (L : TrialEinsteinCenterOperators η θ θ' ℓ R)
  (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
  (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)

include hθ hθ₁ hθR

private theorem center_intensity_integral (x : ↥freeSpace) (hx : weakNorm x ≤ 1) :
    Integrable (fun b => ‖L.wave b x‖ ^ 2) ∧ (∫ b, ‖L.wave b x‖ ^ 2) ≤ 1 := by
  have h := trialEinsteinCenterWave_pair_of_L2 L (trialEinsteinTaperedPosition hθ hθ₁)
    (trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR)
    (trialEinsteinTaperedPosition_norm hθ hθ₁) x x
  have hNorm : weakNorm x * weakNorm x ≤ 1 :=
    (mul_le_mul hx hx (weakNorm_nonneg x) zero_le_one).trans_eq (one_mul _)
  have hMass : (∫ b, ‖L.wave b x‖ ^ 2) ≤ weakNorm x * weakNorm x := by
    simpa only [one_pow, one_mul, pow_two] using h.2
  exact ⟨by simpa only [pow_two] using h.1, hMass.trans hNorm⟩

private theorem center_wave_test_integrable (x z : ↥freeSpace) {B : ℝ} {d : Space3 → ℝ}
    (hd : Measurable d) (hB : ∀ b, |d b| ≤ B) :
    Integrable (fun b => d b * centerPair (L.wave b) x z) := by
  let U := trialEinsteinTaperedPosition hθ hθ₁
  have hU := trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR
  have hInner := (L2.integrable_inner (𝕜 := ℝ) (U (weakHilbert x)) (U (weakHilbert z))).const_mul 2
  have hCenter : Integrable (fun b => centerPair (L.wave b) x z) := by
    apply hInner.congr
    filter_upwards [hU x, hU z] with b hx hz
    change 2 * ⟪(U (weakHilbert x)) b, (U (weakHilbert z)) b⟫_ℝ = centerPair (L.wave b) x z
    rw [hx, hz, centerPair_apply]
  exact hCenter.bdd_mul hd.aestronglyMeasurable (Eventually.of_forall fun b => by
    simpa only [Real.norm_eq_abs] using hB b)

end QG.Scalar.Laboratory
