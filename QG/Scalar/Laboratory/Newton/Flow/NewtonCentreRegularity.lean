import QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearTranslation
import QG.Scalar.Geometry.Dirichlet.SpatialWordRegularity

/-! Smooth energy regularity of the forward-sheared centre. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open _root_.QG.Scalar.Geometry (X_translate)
open _root_.QG.Canonical.SmallBranch (coordinates_congr)
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private def centrePhase (c : Constants) (p : Phase) : Phase :=
  p + trialEinsteinStrongShear c p p

private theorem centrePhase_contDiff (c : Constants) : ContDiff ℝ ∞ (centrePhase c) :=
  contDiff_id.add ((trialEinsteinStrongShear c).contDiff.clm_apply contDiff_id)

private theorem centre_as_inverse (c : Constants) (y : Amp) :
    newtonStrongCentre c y = y + (y - trialEinsteinInverse c y) := by
  unfold newtonStrongCentre trialEinsteinInverse
  rw [sub_sub_cancel]

private theorem centre_translate (c : Constants) {y : Amp} (hy : X 2 y) (b : Space3) :
    newtonStrongCentre c (DS.translate b y) =ᵐ[volume] DS.translate b (newtonStrongCentre c y) := by
  have hLinear : DS.translate b (y + (y - trialEinsteinInverse c y)) =
      DS.translate b y + (DS.translate b y - DS.translate b (trialEinsteinInverse c y)) := by
    funext k
    simp only [DS.translate, Pi.add_apply, Pi.sub_apply, smul_add, smul_sub]
  rw [centre_as_inverse, centre_as_inverse, hLinear]
  filter_upwards [trialEinsteinInverse_translate c b hy] with k hk
  simp only [Pi.add_apply, Pi.sub_apply, hk]

private theorem centre_orbit (c : Constants) {y : Amp} (hy : X 2 y) :
    (fun b : Space3 => coordinates 2 (DS.translate b (newtonStrongCentre c y))) =
      centrePhase c ∘ (fun b => coordinates 2 (DS.translate b y)) := by
  funext b
  have hCentre := newton_strong_centre_coordinates c hy
  have hTranslate := newton_strong_centre_coordinates c (X_translate hy b)
  exact (coordinates_congr (X_translate hCentre.1 b) hTranslate.1 (centre_translate c hy b).symm).trans
    hTranslate.2

/-- The forward centre preserves every weighted energy order of smooth data. -/
theorem newton_centre_smooth (c : Constants) {y : Amp} (hy : SmoothEnergy y) :
    SmoothEnergy (newtonStrongCentre c y) := by
  have hOrbit : ∀ n : ℕ, ContDiff ℝ n
      (fun b : Space3 => coordinates 2 (DS.translate b (newtonStrongCentre c y))) := by
    intro n
    rw [centre_orbit c (hy 2)]
    exact (contDiff_infty.mp (centrePhase_contDiff c) n).comp (contDiff_coordinates_translate hy 2 n)
  exact smoothEnergy_of_spatialWord fun n a =>
    (spatialWord_of_contDiff (newton_strong_centre_coordinates c (hy 2)).1 hOrbit a).1

end QG.Scalar.Laboratory
