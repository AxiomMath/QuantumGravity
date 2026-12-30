import QG.Scalar.Laboratory.Newton.Shear.NewtonShearDilation

/-! Coordinates of the forward and inverse strong shear at a dilated centre. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false

/-- Both orders of forward shear and positive dilation give the same
order-two coordinates. -/
theorem newton_shear_dilation_coordinates (c : Constants) {s : ℝ} (hs : 0 < s)
    {y : Amp} (hy : X 2 y) :
    coordinates 2 (newtonStrongCentre c (dilatedEnergy s y)) =
      coordinates 2 (dilatedEnergy s (newtonStrongCentre c y)) := by
  have hDil := (dilatedEnergy_X_of_pos hs hy).1
  have hCentre := (newton_strong_centre_coordinates c hy).1
  exact QG.Canonical.SmallBranch.coordinates_congr (newton_strong_centre_coordinates c hDil).1
    (dilatedEnergy_X_of_pos hs hCentre).1 (newton_shear_dilation c hs hy)

/-- The literal trial inverse removes the forward shear at a positively
dilated physical centre. -/
theorem newton_shear_scale (c : Constants) {s : ℝ} (hs : 0 < s)
    {y : Amp} (hy : X 2 y) :
    coordinates 2 (trialEinsteinInverse c (dilatedEnergy s (newtonStrongCentre c y))) =
      coordinates 2 (dilatedEnergy s y) := by
  have hDil := (dilatedEnergy_X_of_pos hs hy).1
  have hCentre := (newton_strong_centre_coordinates c hy).1
  have hL := (trialEinsteinInverse_coordinates c
    (newton_strong_centre_coordinates c hDil).1).2
  have hR := (trialEinsteinInverse_coordinates c (dilatedEnergy_X_of_pos hs hCentre).1).2
  rw [hR, ← newton_shear_dilation_coordinates c hs hy, ← hL,
    newton_strong_centre_inverse c hDil]

end QG.Scalar.Laboratory
