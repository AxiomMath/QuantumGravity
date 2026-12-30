import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition

/-! The physical L² cost of the wave part of the center gradient. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private weakNorm weakPair_self from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private centerPair_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterHessian

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- Test the pulled wave against itself and the incident point. Only
the square of the multiplier, integrated against the incident intensity,
enters the estimate. This keeps the exact coefficient one. -/
theorem newton_wave_estimate {η θ θ' : Space3 → ℝ} {A R : ℝ}
    {L : TrialEinsteinCenterOperators η θ θ' A R} (P : TrialEinsteinCenterPullback L)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    {d : Space3 → ℝ} {B : ℝ} (hd : trialEinsteinMultiplierBound d B) (x : ↥freeSpace) :
    let y := P.wavePullback d x
    weakNorm y ^ 2 ≤ (∫ b, ‖L.wave b x‖ ^ 2 * d b ^ 2) ∧
      trialWeakPhasePair y x = 2 * ∫ b, ‖L.wave b x‖ ^ 2 * d b := by
  intro y
  have hSelf : 2 * weakNorm y ^ 2 = ∫ b, d b * centerPair (L.wave b) x y :=
    (weakPair_self y).symm.trans (P.wave_identity d x y ⟨B,hd⟩)
  have hWave (z : ↥freeSpace) : Integrable (fun b => ‖L.wave b z‖ ^ 2) ∧
      (∫ b, ‖L.wave b z‖ ^ 2) ≤ weakNorm z ^ 2 := by
    simpa only [pow_two] using trialEinsteinTaperedPosition_pair L hθ hθ₁ hθR z z
  have hI : Integrable (fun b => ‖L.wave b x‖ ^ 2 * d b ^ 2) := by
    refine ((hWave x).1.mul_const (B ^ 2)).mono'
      ((hWave x).1.aestronglyMeasurable.mul (hd.1.continuous.pow 2).aestronglyMeasurable) ?_
    refine ae_of_all _ fun b => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd.2.2 b).1 2
  constructor
  · have bound : ‖∫ b, d b * centerPair (L.wave b) x y‖ ≤
        ∫ b, (‖L.wave b x‖ ^ 2 * d b ^ 2 + ‖L.wave b y‖ ^ 2) := by
      refine norm_integral_le_of_norm_le (hI.add (hWave y).1) (ae_of_all _ fun b => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul_of_nonneg_left (centerPair_abs _ _ _) (abs_nonneg _)).trans ?_
      change |d b| * (2 * (‖L.wave b x‖ * ‖L.wave b y‖)) ≤
        ‖L.wave b x‖ ^ 2 * d b ^ 2 + ‖L.wave b y‖ ^ 2
      have h := sq_nonneg (‖L.wave b x‖ * |d b| - ‖L.wave b y‖)
      rw [sub_sq, mul_pow, sq_abs] at h
      linarith only [h]
    rw [← hSelf,Real.norm_of_nonneg (by positivity),integral_add hI (hWave y).1] at bound
    linarith only [bound,(hWave y).2]
  · rw [P.wave_identity d x x ⟨B,hd⟩, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun b => ?_
    simp only [centerPair_apply, real_inner_self_eq_norm_sq]
    ring

end QG.Scalar.Laboratory
