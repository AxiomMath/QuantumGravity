import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearScale
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

/-! The inverse shear commutes with positive dilation on the strong free phase. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (coordinates_add)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private inverseShear shear shear_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem forwardShear_point (c : Constants) {y : Amp} (hy : X 2 y) :
    trialStrongPoint hy + shear c (trialStrongPoint hy) (trialStrongPoint hy) =
      trialStrongPoint (newton_strong_centre_coordinates c hy).1 := by
  rw [shear_apply]
  exact Subtype.ext (coordinates_add hy (trialEnergyConfiguration_X _)).symm

private theorem forwardShear_dilation (c : Constants) {s : ℝ} (hs : 0 < s) (x : ↥freeSpace) :
    newtonPhaseDilation hs x + shear c (newtonPhaseDilation hs x) (newtonPhaseDilation hs x) =
      newtonPhaseDilation hs (x + shear c x x) := by
  obtain ⟨y, hy, hyx⟩ := freeSpace_realize x.property
  rw [← (Subtype.ext hyx : trialStrongPoint hy = x), newtonPhaseDilation_apply,
    forwardShear_point, forwardShear_point, newtonPhaseDilation_apply]
  exact Subtype.ext (newton_shear_dilation_coordinates c hs hy)

/-- The same quadratic correction appears in both signs of the shear.
Its covariance gives inverse shear covariance on the entire strong phase. -/
theorem newton_inverse_shear_dilation (c : Constants) {s : ℝ} (hs : 0 < s) (x : ↥freeSpace) :
    inverseShear c (newtonPhaseDilation hs x) = newtonPhaseDilation hs (inverseShear c x) := by
  have hShear := add_left_cancel ((forwardShear_dilation c hs x).trans
    (map_add (newtonPhaseDilation hs) x (shear c x x)))
  simp only [inverseShear, map_sub, hShear]

end QG.Scalar.Laboratory
