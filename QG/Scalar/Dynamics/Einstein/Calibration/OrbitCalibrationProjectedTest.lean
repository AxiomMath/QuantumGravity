import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedLegs
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskSum
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal

/-! The frequency-weighted projected derivative reads the masked strong shear. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open private projected_strong_spin_ae from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedLegs
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem projected_point_shift {f : Amp} (hf : Amplitude f) :
    shift (frameRep (orbitPoint hf)) = shift f :=
  shift_congr (screen_valid (orbitPoint hf)) hf (orbit_point_rep hf)

/-- After physical dilation, the three equal derivative slots contract against
the inverse-weighted test on the same conserving plane. -/
theorem orbit_projected_strong_test (c : Constants) (j : ℕ) {B : ℝ} (hB : 0 < B)
    {x z : Amp} (hx : Amplitude x) (h₂ : X 2 x) (hz : Amplitude z)
    (ht : Amplitude (weightAmp (fun k => ‖k‖) z)) :
    let u := trialStrongWhiteInput (coordinates 2 x)
    let v := orbitSlot (orbitPoint hx) (2 : Fin 3) (orbitPoint ht)
    3 * ((B⁻¹)^2 * orbitProjected c j (fun i => Real.sqrt B • orbitDilate hB (v i))) =
      ⟪orbitMaskRiesz c (OrbitMask.unit j hB) u u,
        shift (weightedAmp z fun k => (bracket k ^ 2)⁻¹)⟫_ℝ := by
  intro u v
  rw [orbit_projected_dilation, orbit_mask_riesz_inner]
  have h₀ : v 0 = orbitPoint hx := by simp [v, orbitSlot]
  have h₁ : v 1 = orbitPoint hx := by simp [v, orbitSlot]
  have h₂' : v 2 = orbitPoint ht := by simp [v, orbitSlot]
  rw [h₀, h₁, h₂', projected_point_shift hx, projected_point_shift ht]
  have hI (a : Spins 3) :
      (∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinPlaneCubic c k a)
        (frameRep (shift x)) (frameRep (shift x))
        (frameRep (shift (weightAmp (fun k => ‖k‖) z))) p) =
      ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => ((OrbitMask.unit j hB).value k : ℂ) * trialEinsteinStrongSymbol c k a)
        (frameRep u) (frameRep u)
        (frameRep (shift (weightedAmp z fun k => (bracket k ^ 2)⁻¹))) p :=
    integral_congr_ae (projected_strong_spin_ae c j B hx h₂ hz ht a)
  simp_rw [hI]
  ring

/-- On the physical test the same derivative reads the masked configuration
with the positive imaginary-pairing convention of the commuting projection. -/
theorem orbit_projected_configuration_test (c : Constants) (j : ℕ) {B : ℝ} (hB : 0 < B)
    {x z : Amp} (hx : Amplitude x) (h₂ : X 2 x) (hz : Amplitude z)
    (ht : Amplitude (weightAmp (fun k => ‖k‖) z)) :
    let u := trialStrongWhiteInput (coordinates 2 x)
    let v := orbitSlot (orbitPoint hx) (2 : Fin 3) (orbitPoint ht)
    3 * ((B⁻¹)^2 * orbitProjected c j (fun i => Real.sqrt B • orbitDilate hB (v i))) =
      2 * (pairAmp (trialEnergyConfiguration (orbitMaskRiesz c (OrbitMask.unit j hB) u u)) z).im := by
  intro u v
  rw [orbit_projected_strong_test c j hB hx h₂ hz ht,
    Boson.shift_inner _ (orbit_projected_inverse_weight_valid hz),
    trialEnergyConfiguration, weighted_amp_pair]

end QG.Scalar.Dynamics.Einstein
