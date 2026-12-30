import QG.Scalar.Fields.Newton.Angular.HighAngularLone
import QG.Scalar.Fields.Newton.Angular.HighAngularWindow
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! Finite Fourier support gives a uniform center bound for the wave and window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private component_set_lone from QG.Scalar.Fields.Newton.Angular.HighAngularLone
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

private theorem thin_taper_lone {v : Amp} (hv : Amplitude v)
    {θ : Space3 → ℝ} (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    {A : Set Space3} (hA : MeasurableSet A) (hV : volume A < ⊤) (hSupport : ∀ k ∉ A, v k = 0)
    (i : Component) :
    Integrable (fun k => ‖weightAmp θ v k i‖) ∧
      (∫ k, ‖weightAmp θ v k i‖) ≤ Real.sqrt (volume.real A) * normAmp v := by
  obtain ⟨hOn, hBound⟩ := component_set_lone hv i hV.ne
  have he : A.indicator (fun k => ‖v k i‖) = fun k => ‖v k i‖ := by
    funext k
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk, hSupport k hk, Pi.zero_apply, norm_zero]
  have hI : Integrable (fun k => ‖v k i‖) := he ▸ hOn.integrable_indicator hA
  have hDom (k : Space3) : ‖weightAmp θ v k i‖ ≤ ‖v k i‖ := by
    change ‖(θ k : ℂ) * v k i‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_of_nonneg (hθ₁ k).1).trans_le (hθ₁ k).2)
  have hMeas : AEStronglyMeasurable (fun k => ‖weightAmp θ v k i‖) volume :=
    ((Complex.continuous_ofReal.measurable.comp hθ).aestronglyMeasurable.mul
      (hv.1 i).aestronglyMeasurable).norm
  have hTaper := hI.mono' hMeas (Eventually.of_forall fun k => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hDom k)
  refine ⟨hTaper, (integral_mono hTaper hI hDom).trans ?_⟩
  rw [← he, integral_indicator hA]
  exact hBound

/-- At each center the wave and the localized weak phase both gain the
square root of the Fourier support volume. -/
theorem high_thin_wave {η θ θ' : Space3 → ℝ} {ℓ R : ℝ}
    (Z : TrialEinsteinCenterOperators η θ θ' ℓ R)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1) (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : Amp} {A : Set Space3}, X 2 v → MeasurableSet A → volume A < ⊤ →
      (∀ k ∉ A, v k = 0) → ∀ b, let P := C * (Real.sqrt (volume.real A) * normAmp v)
      ‖Z.wave b (newtonPoint v)‖ ≤ P ∧ weakNorm (Z.localize b (newtonPoint v)) ≤ P := by
  obtain ⟨K, hK, hLocal⟩ := high_angular_window Z hθ'₁
  let W := Real.sqrt (Fintype.card Component : ℝ) * |trialFourierScale|
  let C := max K W
  refine ⟨C, hK.trans_le (le_max_left _ _), ?_⟩
  intro v A hv hA hV hSupport b P
  let T := Real.sqrt (volume.real A) * normAmp v
  have hT : 0 ≤ T := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hL (i : Component) := thin_taper_lone (amplitude_norm_of_X hv).1 hθ hθ₁ hA hV hSupport i
  have hWave (i : Component) :
      ‖(Z.wave b (trialStrongPoint hv)).ofLp i‖ ≤ |trialFourierScale| * T := by
    rw [Z.wave_apply b hv i, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_integral_le_of_norm_le (hL i).1 (Eventually.of_forall fun k => ?_)).trans (hL i).2
    rw [norm_mul, norm_cis_delay, one_mul]
    rfl
  rw [newton_point_eq hv]
  refine ⟨?_, ((hLocal hv hT hL b).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hT)⟩
  rw [PiLp.norm_eq_of_L2]
  calc
    _ ≤ Real.sqrt (∑ _ : Component, (|trialFourierScale| * T) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hWave i) _)
    _ = W * T := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (mul_nonneg (abs_nonneg _) hT)]
      dsimp only [W]
      ring
    _ ≤ P := mul_le_mul_of_nonneg_right (le_max_right _ _) hT

end QG.Scalar.Fields
