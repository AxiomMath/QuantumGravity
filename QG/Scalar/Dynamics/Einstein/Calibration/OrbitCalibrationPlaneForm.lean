import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane
import QG.Scalar.Fields.Operators.LabelDual
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterLocalize
import QG.Scalar.Geometry.Dirichlet.Buffers

/-! The real assigned cubic of annular localized waves on the screen space. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open Canonical.SmallBranch (coordinates_congr)
open private centerLocalHilbertLinear from QG.Scalar.Fields.Newton.Cubic.NewtonCenterLocalize
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private localizedWave_congr_ae from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private coordinates_ae from QG.Scalar.Geometry.Flow.CutFlowMultiplier
open private responseCalibrationChi_measurable responseCalibrationChi_mem
  responseCalibrationChi_integrable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

set_option autoImplicit false

private abbrev planeLocalWave {j : ℕ} (t : Index j) (ℓ : ℝ) (z : Amp) (p : Space3) : Amp :=
  trialLocalizedWave (patch ℓ) (responseCalibrationChi (radius t))
    (responseCalibrationChi (radius t)) p z

private theorem plane_patch_bound (ℓ : ℝ) (p : Space3) : |patch ℓ p| ≤ 1 :=
  (abs_of_nonneg (trialPositionBump_range _).1).trans_le (trialPositionBump_range _).2

private theorem plane_local_wave_valid {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {z : Amp} (hz : Amplitude z) (p : Space3) : Amplitude (planeLocalWave t ℓ z p) :=
  (responseCalibration_localize_bound (patch_measurable ℓ) (plane_patch_bound ℓ)
    (patch_integrable hℓ) p (radius t) hz).1

private theorem plane_local_wave_congr {j : ℕ} (t : Index j) (ℓ : ℝ)
    {y z : Amp} (h : y =ᵐ[volume] z) (p : Space3) :
    planeLocalWave t ℓ y p = planeLocalWave t ℓ z p := by
  funext k a
  exact localizedWave_congr_ae _ _ _ p (fun d => h.mono fun q hq => congrFun hq d) k a

private def planeScreenCoordinates : ↥screenSpace →ₗ[ℝ] TrialColumnSpace where
  toFun z := coordinates 0 (frameRep z)
  map_add' y z := by
    have hy := trialAmplitude_x_zero (screen_valid y)
    have hz := trialAmplitude_x_zero (screen_valid z)
    exact (coordinates_congr (trialAmplitude_x_zero (screen_valid (y + z))) (x_add hy hz)
      (frameRep_add (y : RealFrameAmbient) (z : RealFrameAmbient))).trans (coordinates_add hy hz)
  map_smul' a z := by
    have hz := trialAmplitude_x_zero (screen_valid z)
    have he : frameRep (a • z : ↥screenSpace) =ᵐ[volume] a • frameRep z := by
      change frameRep (a • (z : RealFrameAmbient)) =ᵐ[volume] a • frameRep (z : RealFrameAmbient)
      filter_upwards [Lp.coeFn_smul a (z : RealFrameAmbient)] with k hk
      exact congrArg WithLp.ofLp hk
    exact (coordinates_congr (trialAmplitude_x_zero (screen_valid (a • z))) (x_smul a hz) he).trans
      (coordinates_smul a hz)

private def planeLocalCoordinates {j : ℕ} (t : Index j) (ℓ : ℝ) (p : Space3) :
    ↥screenSpace →ₗ[ℝ] TrialColumnSpace :=
  (centerLocalHilbertLinear (patch_measurable ℓ) (plane_patch_bound ℓ)
    (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t))
    (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t)) p).comp
      planeScreenCoordinates

private theorem plane_local_coordinates_apply {j : ℕ} (t : Index j) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (p : Space3) (z : ↥screenSpace) :
    planeLocalCoordinates t ℓ p z = coordinates 0 (planeLocalWave t ℓ (frameRep z) p) := by
  let v := planeScreenCoordinates z
  have hRep (d : Component) : (fun k => v d k) =ᵐ[volume] fun k => frameRep z k d := by
    change ⇑(coordinates 0 (frameRep z) d) =ᵐ[volume] fun k => frameRep z k d
    simpa only [xWeight, weightedAmp, pow_zero, one_smul] using
      coordinates_ae (trialAmplitude_x_zero (screen_valid z)) d
  have hw := trialLocalHilbert_ae (patch_measurable ℓ) (plane_patch_bound ℓ)
    (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t))
    (responseCalibrationChi_measurable (radius t)) (responseCalibrationChi_mem (radius t)) p
    (patch_integrable hℓ) v (fun d => responseCalibrationChi_integrable (radius t) (Lp.memLp (v d)))
  have hX := trialAmplitude_x_zero (plane_local_wave_valid t hℓ (screen_valid z) p)
  funext a
  apply Lp.ext
  filter_upwards [hw, coordinates_ae hX a] with k hk hCoord
  have hWave := localizedWave_congr_ae (patch ℓ) (responseCalibrationChi (radius t))
    (responseCalibrationChi (radius t)) p hRep k a
  exact (hk a).trans (hWave.trans
    (by simpa only [xWeight, weightedAmp, pow_zero, one_smul] using hCoord.symm))

/-- The real assigned cubic of the three independently localized screen inputs. -/
def orbitPlaneForm {j : ℕ} (c : Constants) (s : Fin 3 → Index j) {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (p : Space3) : MultilinearMap ℝ (fun _ : Fin 3 => ↥screenSpace) ℝ :=
  Complex.reLm.compMultilinearMap
    (((assignedMask s).term c).form.toMultilinearMap.compLinearMap
      (fun t => planeLocalCoordinates (s t) ℓ p))

theorem orbit_plane_form_apply {j : ℕ} (c : Constants) (s : Fin 3 → Index j) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (p : Space3) (z : Fin 3 → ↥screenSpace) :
    orbitPlaneForm c s hℓ p z =
      (((assignedMask s).term c).form
        (fun t => coordinates 0 (planeLocalWave (s t) ℓ (frameRep (z t)) p))).re := by
  change (((assignedMask s).term c).form (fun t => planeLocalCoordinates (s t) ℓ p (z t))).re = _
  simp_rw [plane_local_coordinates_apply _ hℓ]

/-- The actual real cubic is unchanged by almost-everywhere replacement
of any of its three incoming amplitudes. -/
theorem orbit_plane_form_congr_ae {j : ℕ} (c : Constants) (s : Fin 3 → Index j) (ℓ : ℝ)
    {y z : Fin 3 → Amp} (h : ∀ t, y t =ᵐ[volume] z t) (p : Space3) :
    (((assignedMask s).term c).form (fun t => coordinates 0 (planeLocalWave (s t) ℓ (y t) p))).re =
      (((assignedMask s).term c).form (fun t => coordinates 0 (planeLocalWave (s t) ℓ (z t) p))).re := by
  exact congrArg (fun v : Fin 3 → TrialColumnSpace => (((assignedMask s).term c).form v).re)
    (funext fun t => congrArg (coordinates 0) (plane_local_wave_congr (s t) ℓ (h t) p))

end QG.Scalar.Dynamics.Einstein
