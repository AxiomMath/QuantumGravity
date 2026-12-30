import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSystem
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFirstError

/-! The physical first-variation error of a colour bank is the sum of its dyad errors. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem correction_pair_inner {z : Amp} (hz : Amplitude z) (w : realFrameSpace) :
    2 * (pairAmp (trialEnergyConfiguration w) z).im =
      ⟪w, shift (weightedAmp z fun k => (bracket k ^ 2)⁻¹)⟫_ℝ := by
  rw [Boson.shift_inner _ (orbit_projected_inverse_weight_valid hz),
    trialEnergyConfiguration, weighted_amp_pair]

private theorem orbit_slot_dilation {B : ℝ} (hB : 0 < B) (x v : screenSpace) :
    orbitSlot (Real.sqrt B • orbitDilate hB x) (2 : Fin 3) (Real.sqrt B • orbitDilate hB v) =
      fun i => Real.sqrt B • orbitDilate hB (orbitSlot x 2 v i) := by
  funext i
  by_cases hi : i = 2
  · simp [orbitSlot, hi]
  · simp [orbitSlot, hi]

namespace OrbitBank

/-- The derivative tested on the frequency-weighted physical input differs
from the bank's masked configuration pairing by the sum of the dyad errors. -/
theorem error_sum (S : OrbitBank) (c : Constants) {x z : Amp}
    (hx : Amplitude x) (h₂ : X 2 x) (hz : Amplitude z)
    (ht : Amplitude (weightAmp (fun k => ‖k‖) z)) :
    fderiv ℝ (S.energy c) (orbitPoint hx) (orbitPoint ht) -
        2 * (pairAmp (orbitCorrection c (OrbitMask.bank S.windows S.first S.colour S.positive) x) z).im =
      ∑ d ∈ S.indices, orbitDyadError c (S.stage d) (S.width_pos (S.stage d)) (S.ratio_pos d)
        (orbitPoint hx) (orbitPoint ht) := by
  let u := trialStrongWhiteInput (coordinates 2 x)
  have hBank :
      2 * (pairAmp (orbitCorrection c (OrbitMask.bank S.windows S.first S.colour S.positive) x) z).im =
        ∑ d ∈ S.indices, 2 * (pairAmp
          (trialEnergyConfiguration (orbitMaskRiesz c (OrbitMask.unit (S.stage d) (S.ratio_pos d)) u u))
          z).im := by
    change 2 * (pairAmp (trialEnergyConfiguration
      (orbitMaskRiesz c (OrbitMask.bank S.windows S.first S.colour S.positive) u u)) z).im = _
    simp_rw [correction_pair_inner hz]
    rw [orbit_mask_riesz_bank_sum c S.windows S.first S.colour S.positive, sum_inner]
    rfl
  rw [S.differential, sum_apply, hBank, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hProjected := orbit_projected_configuration_test c (S.stage d) (S.ratio_pos d) hx h₂ hz ht
  dsimp only at hProjected
  rw [OrbitBank.dyad, orbit_dyad_first, orbitDyadError, orbit_first_error_apply,
    orbit_slot_dilation, ← hProjected]
  ring

end OrbitBank

end QG.Scalar.Dynamics.Einstein
