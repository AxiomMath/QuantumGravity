import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual
import QG.Scalar.Geometry.Flow.WordNorm

/-! The projected real cubic as a continuous multilinear form on the screen space. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open Canonical.SmallBranch (coordinates_congr)
open private planeScreenCoordinates plane_local_wave_valid from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneForm
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private orbit_calibration_cut_valid orbit_calibration_screen_point from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

private def planeScreenCoordinatesContinuous : E →L[ℝ] TrialColumnSpace :=
  planeScreenCoordinates.mkContinuous 1 fun x => by
    change ‖coordinates 0 (frameRep x)‖ ≤ 1 * ‖x‖
    rw [one_mul, ← orbit_screen_norm x, ← xNorm_zero_eq_normAmp]
    exact coordinates_norm_le_xNorm (trialAmplitude_x_zero (screen_valid x))

private def orbitPlaneContinuous {j : ℕ} (c : Constants) (s : Fin 3 → Index j) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ :=
  Complex.reCLM.compContinuousMultilinearMap
    ((((assignedMask s).term c).form).compContinuousLinearMap fun _ => planeScreenCoordinatesContinuous)

/-- The real assigned cubic after restricting each physical input to its
assigned momentum annulus. -/
def orbitPlaneProjection {j : ℕ} (c : Constants) (s : Fin 3 → Index j) :
    MultilinearMap ℝ (fun _ : Fin 3 => E) ℝ :=
  ((orbitPlaneContinuous c s).compContinuousLinearMap
    fun t => orbitCalibrationAnnularCut (radius (s t))).toMultilinearMap

theorem orbit_plane_projection_apply {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    (z : Fin 3 → E) : orbitPlaneProjection c s z =
      (((assignedMask s).term c).form (fun t => coordinates 0
        (weightAmp (responseCalibrationChi (radius (s t))) (frameRep (z t))))).re := by
  change (((assignedMask s).term c).form (fun t => coordinates 0
    (frameRep (orbitCalibrationAnnularCut (radius (s t)) (z t))))).re = _
  apply congrArg (fun a : Fin 3 → TrialColumnSpace => (((assignedMask s).term c).form a).re)
  funext t
  let x := z t
  let R := radius (s t)
  have hc := orbit_calibration_cut_valid R (screen_valid x)
  have hP : orbitCalibrationAnnularCut R x = orbitPoint hc :=
    (congrArg (orbitCalibrationAnnularCut R) (orbit_calibration_screen_point x).symm).trans
      (orbit_calibration_cut_apply R (screen_valid x) hc)
  change coordinates 0 (frameRep (orbitCalibrationAnnularCut R x)) = _
  rw [hP]
  exact coordinates_congr (trialAmplitude_x_zero (screen_valid (orbitPoint hc)))
    (trialAmplitude_x_zero hc) (orbit_point_rep hc)

private theorem orbit_plane_form_localizer {j : ℕ} (c : Constants) (s : Fin 3 → Index j)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3) (z : Fin 3 → E) :
    orbitPlaneForm c s hℓ p z =
      orbitPlaneContinuous c s (fun t => orbitCalibrationLocalizer (radius (s t)) ℓ p (z t)) := by
  rw [orbit_plane_form_apply]
  change _ = (((assignedMask s).term c).form (fun t => coordinates 0
    (frameRep (orbitCalibrationLocalizer (radius (s t)) ℓ p (z t))))).re
  apply congrArg (fun a : Fin 3 → TrialColumnSpace => (((assignedMask s).term c).form a).re)
  funext t
  let x := z t
  let R := radius (s t)
  have hw := plane_local_wave_valid (s t) hℓ (screen_valid x) p
  have hK : orbitCalibrationLocalizer R ℓ p x = orbitPoint hw :=
    (congrArg (orbitCalibrationLocalizer R ℓ p) (orbit_calibration_screen_point x).symm).trans
      (orbit_calibration_localizer_apply R hℓ p (screen_valid x) hw)
  change _ = coordinates 0 (frameRep (orbitCalibrationLocalizer R ℓ p x))
  rw [hK]
  exact coordinates_congr (trialAmplitude_x_zero hw)
    (trialAmplitude_x_zero (screen_valid (orbitPoint hw))) (orbit_point_rep hw).symm

end QG.Scalar.Dynamics.Einstein
