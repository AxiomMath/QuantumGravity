import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

/-! The center wave and the screened localizer under spatial translation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Scattering _root_.QG.Scalar.Geometry Canonical.BH.RegularFlow
open private trialFourierScale from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedFourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem phase_translate_apply (s b k : Space3) (y : Amp) (d : Component) :
    cis ⟪s,k⟫_ℝ * DS.translate b y k d = cis ⟪s - b,k⟫_ℝ * y k d := by
  rw [inner_sub_left, sub_eq_add_neg, cis_add_delay]
  simp only [DS.translate, Pi.smul_apply, smul_eq_mul, real_inner_comm b k, mul_assoc]

/-- Translating the incoming wave shifts the window center in the
untranslated calculation and translates the resulting screened wave. -/
theorem newton_localized_wave_translate (g θ θ' : Space3 → ℝ)
    (b s : Space3) (y : Amp) :
    trialLocalizedWave g θ θ' s (DS.translate b y) =
      DS.translate b (trialLocalizedWave g θ θ' (s - b) y) := by
  funext p d
  have hPhase : cis ⟪s,p⟫_ℝ ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ hPhase
  rw [phase_translate_apply s b p (trialLocalizedWave g θ θ' (s - b) y) d,
    trialLocalizedWave_center g θ θ' (s - b) p y d]
  simpa only [phase_translate_apply] using
    trialLocalizedWave_center g θ θ' s p (DS.translate b y) d

/-- The actual inverse Fourier evaluation of the translated input is
the original wave evaluated at the shifted center. -/
theorem newton_center_wave_translate {η θ θ' : Space3 → ℝ} {A R : ℝ}
    (L : TrialEinsteinCenterOperators η θ θ' A R) {y : Amp} (hy : X 2 y) (b s : Space3) :
    L.wave s (trialStrongPoint (X_translate hy b)) =
      L.wave (s - b) (trialStrongPoint hy) := by
  apply PiLp.ext
  intro d
  rw [L.wave_apply, L.wave_apply]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => by
    dsimp only
    rw [mul_left_comm (cis ⟪s,k⟫_ℝ) (θ k : ℂ), phase_translate_apply, mul_left_comm (θ k : ℂ)]

end QG.Scalar.Laboratory
