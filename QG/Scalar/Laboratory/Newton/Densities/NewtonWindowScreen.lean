import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowMultiply
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert

/-! The original tapered Fourier screen as a continuous linear map in the window. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields
open QG.Scalar.Records (rotorSpatialInverse)
open private trialLocalInputTaper from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalHilbert
open private trialLocalScalarMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalFourierNorm
open private trialScreenEntry from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenL2
open private complexAngularForward from QG.Scalar.Fields.Peierls.WaitAngularInverse

set_option autoImplicit false

/-- The two tapers and the tensor screen are fixed while the position
multiplier varies in the space of bounded continuous real windows. -/
def newtonWindowScreen {θ θ' : Space3 → ℝ}
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (v : TrialColumnSpace) : (Space3 →ᵇ ℝ) →L[ℝ] TrialColumnSpace :=
  ContinuousLinearMap.pi fun a => ∑ d,
    (trialScreenEntry hθ' hθ'₁ a d).restrictScalars ℝ ∘L complexAngularForward ∘L
      newtonWindowMultiply (rotorSpatialInverse ℂ (trialLocalInputTaper hθ hθ₁ (v d)))

theorem newton_window_screen_eq {g θ θ' : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1)
    (hθ : Measurable θ) (hθ₁ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : Measurable θ') (hθ'₁ : ∀ k, θ' k ∈ Icc 0 1)
    (b : Space3) (v : TrialColumnSpace) (f : Space3 →ᵇ ℝ) (hf : ∀ p, f p = g (p - b)) :
    newtonWindowScreen hθ hθ₁ hθ' hθ'₁ v f =
      trialLocalHilbert hg hG hθ hθ₁ hθ' hθ'₁ b v := by
  have hMul (w : WaveFourierL2) :
      newtonWindowMultiply w f = trialLocalScalarMultiplier hg hG b w := by
    apply Lp.ext
    filter_upwards [newtonWindowMultiply_ae w f,
      waveL2Multiplier_ae (Complex.continuous_ofReal.measurable.comp (hg.comp (measurable_id.sub_const b)))
        (fun p => (Complex.norm_real (g (p - b))).trans_le (hG (p - b))) w] with p h₁ h₂
    change trialLocalScalarMultiplier hg hG b w p = (g (p - b) : ℂ) * w p at h₂
    rw [h₁, h₂, hf]
  funext a
  simp only [newtonWindowScreen, ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    trialLocalHilbert, trialLocalScreenL2, trialLocalScalarWindow, hMul]

end QG.Scalar.Laboratory
