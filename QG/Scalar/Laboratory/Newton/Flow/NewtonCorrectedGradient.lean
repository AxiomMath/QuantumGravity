import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientMatch
import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

/-! Identify the fitted energy gradient on the forward-sheared physical centres. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet Scattering
open private inverseShear inverseShear_apply coordinateGradient coordinateGradient_at
  correctedGradient shearAdjoint trialScreen trialScreen_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialEinsteinStrongAdjointRiesz trialRotatePhase
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint
open private trialEnergyConfiguration_weight
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearCoordinates

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- Adding back the free gradient at the sheared point gives the evolution
gradient with the adjoint correction evaluated at the original centre. -/
theorem newton_corrected_gradient {c : Constants} {C : Chart c} (e : Canonical.Evolution C) :
    ∃ r > (0 : ℝ), r ≤ e.radius ∧ ∀ {y : Amp}, inBall r y →
      ∀ hx : X 2 (newtonStrongCentre c y),
        let P := trialStrongPoint hx
        ((trialEinsteinPhysicalGradient c).gradient P : Phase) + (P : Phase) =
          coordinates 2 (e.grad y) -
            trialEinsteinStrongAdjoint c (coordinates 2 y) (coordinates 2 (e.grad y)) := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  let r := min e.radius G.radius
  refine ⟨r, lt_min e.positive.1 G.positive, min_le_left _ _, ?_⟩
  intro y hy hx P
  let p := coordinates 2 y
  let q := coordinates 2 (e.grad y)
  have hye : inBall e.radius y := ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  have heX : X 2 (e.grad y) := (e.analytic y hye).1
  have hCoordinate := SmallBranch.coordinates_congr heX (G.grad_X y)
    (newton_gradient_match e G hye hyG)
  have hInverse : inverseShear c P = trialStrongPoint hy.1 := by
    change inverseShear c (trialStrongPoint hx) = _
    rw [inverseShear_apply]
    apply Subtype.ext
    change coordinates 2 (trialEinsteinInverse c (newtonStrongCentre c y)) = p
    rw [newton_strong_centre_inverse c hy.1]
  have hGradient : coordinateGradient G (inverseShear c P) = trialStrongPoint heX := by
    rw [hInverse, coordinateGradient_at]
    exact Subtype.ext hCoordinate.symm
  have hWhite : trialStrongWhiteInput (P : Phase) = trialStrongWhiteInput p := by
    let u := trialStrongWhiteInput p
    let w := trialEinsteinStrongRiesz c u u
    have hCentre : (P : Phase) = p + coordinates 2 (trialEnergyConfiguration w) :=
      coordinates_add hy.1 (trialEnergyConfiguration_X w)
    rw [hCentre, map_add, trialStrongWhiteInput_coordinates (trialEnergyConfiguration_X w),
      trialEnergyConfiguration_weight, shift_config, add_zero]
  have hRiesz : trialEinsteinStrongAdjointRiesz c (P : Phase) q =
      trialEinsteinStrongAdjointRiesz c p q := by
    simp only [trialEinsteinStrongAdjointRiesz, add_apply,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply, hWhite]
  have hAdjoint : trialEinsteinStrongAdjoint c (P : Phase) q = trialEinsteinStrongAdjoint c p q := by
    change trialRotatePhase (trialConfigurationCoordinates (trialEinsteinStrongAdjointRiesz c (P : Phase) q)) =
      trialRotatePhase (trialConfigurationCoordinates (trialEinsteinStrongAdjointRiesz c p q))
    rw [hRiesz]
  have hScreen : (shearAdjoint c P (trialStrongPoint heX) : Phase) =
      trialEinsteinStrongAdjoint c p q := by
    obtain ⟨hX, hCoord, _⟩ := trialEinsteinStrongAdjoint_physical c (z := y) heX hy.1
    change (trialScreen (trialEinsteinStrongAdjoint c (P : Phase) q) : Phase) = _
    rw [hAdjoint, ← hCoord, trialScreen_physical hX]
    rfl
  have hDefinition : (trialEinsteinPhysicalGradient c).gradient = correctedGradient G := rfl
  have hCorrected : correctedGradient G P =
      trialStrongPoint heX - shearAdjoint c P (trialStrongPoint heX) - P := by
    simp only [correctedGradient, hGradient]
  rw [hDefinition, hCorrected]
  change q - (shearAdjoint c P (trialStrongPoint heX) : Phase) - (P : Phase) + (P : Phase) = _
  rw [sub_add_cancel, hScreen]

end QG.Scalar.Laboratory
