import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationField
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocityDifference

/-! Uniform bounds on the two physical tests of a field error. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open QG.Scalar.Geometry (xNorm_nonneg)

set_option autoImplicit false

/-- On an order-two ball, the field error is tested by two amplitudes with
a norm bound independent of the bank and the correction mask. -/
theorem orbit_velocity_budget (c : Constants) (r : ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ (S : OrbitBank) (M : OrbitMask) {x : Amp} (hx : Amplitude x),
      X 2 x → xNorm 2 x ≤ r →
      ∃ z : Amp, Amplitude z ∧ normAmp z ≤ A ∧
        ∃ ht : Amplitude (weightAmp (fun k => ‖k‖) z), ‖orbitPoint ht‖ ≤ A ∧
          fderiv ℝ (S.energy c) (orbitPoint hx) (orbitPoint ht) -
            2 * (pairAmp (orbitCorrection c M x) z).im =
              2 * normAmp (S.field c (orbitPoint hx) - orbitCorrection c M x)^2 := by
  obtain ⟨C, hC, hField⟩ := OrbitBank.field_order c 2
  obtain ⟨D, hD, hCorrection⟩ := orbit_correction_bound c
  refine ⟨(C + D) * r^2, by positivity, fun S M x hx hx₂ hr => ?_⟩
  let F := fderiv ℝ (S.energy c) (orbitPoint hx)
  let u := orbitCorrection c M x
  obtain ⟨hF, hFieldNorm⟩ := hField S hx hx₂ hx₂
  have hBudget : xNorm 2 (orbitVelocity F) + xNorm 2 u ≤ (C + D) * r^2 := calc
    _ ≤ C * xNorm 2 x * xNorm 2 x + D * xNorm 2 x ^ 2 :=
      add_le_add hFieldNorm (hCorrection M hx₂)
    _ = (C + D) * xNorm 2 x ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg 2 x) hr 2) (add_nonneg hC hD)
  obtain ⟨hz, hzNorm, ht, htNorm, hTest⟩ :=
    orbit_velocity_difference F u hF (orbit_correction_X c M x)
  refine ⟨_, hz, hzNorm.trans hBudget, ht, ?_, hTest ht⟩
  rw [orbit_point_norm]
  exact htNorm.trans hBudget

end QG.Scalar.Dynamics.Einstein
