import QG.Scalar.Integration.Propagation.RegisteredComovingTest
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! The first-leg kick weight follows from the second energy moment. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation QG.Scalar.Integration.RegisteredQuiet
open private softLabel_weight_ae softLabel_radial_le from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false

/-- The square-root frequency in the kick weight removes the inverse
frequency of the amplitude, with a fixed factor from the Planck constant. -/
theorem kick_weight_of_X (c : Constants) {y : Amp} (hy : X 2 y) :
    Amplitude (weightAmp (fun k : Space3 => QG.Scalar.Integration.RegisteredQuiet.poly 2 k * Real.sqrt ‖k‖) (toAmp c y)) ∧
      normAmp (weightAmp (fun k : Space3 => QG.Scalar.Integration.RegisteredQuiet.poly 2 k * Real.sqrt ‖k‖) (toAmp c y)) ≤
        (4 / Real.sqrt c.hbar) * xNorm 2 y := by
  let w (k : Space3) := poly 2 k * Real.sqrt ‖k‖
  let s := Real.sqrt c.hbar
  have hs : 0 < s := Real.sqrt_pos.mpr c.quantum
  obtain ⟨hW, hNorm⟩ := Geometry.weighted_amplitude_of_X hy (w := poly 2)
    (by unfold poly; fun_prop) (B := 4) (fun k => by
      rw [abs_of_nonneg (by unfold poly; positivity)]
      simpa only [poly, show (2 : ℝ)^2 = 4 by norm_num] using softLabel_radial_le 2 k)
  have hWeight (k : Space3) : w k = s⁻¹ * softConcentrationWeight c 2 k := by
    unfold w poly softConcentrationWeight
    rw [Real.sqrt_mul c.quantum.le]
    change _ = s⁻¹ * ((1 + ‖k‖)^2 * (s * Real.sqrt ‖k‖))
    rw [mul_left_comm ((1 + ‖k‖)^2) s, inv_mul_cancel_left₀ hs.ne']
  have hEq : weightAmp w (toAmp c y) =ᵐ[volume] s⁻¹ • weightedAmp y (poly 2) := by
    filter_upwards [softLabel_weight_ae c 2 y] with k hk
    change w k • toAmp c y k = s⁻¹ • weightedAmp y (poly 2) k
    rw [hWeight, ← smul_smul]
    exact congrArg (s⁻¹ • ·) hk
  refine ⟨(amplitude_congr hEq).mpr (line_valid hW s⁻¹), ?_⟩
  rw [normAmp_congr hEq, amp_real_smul, normAmp_smul_eq hW, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  change s⁻¹ * normAmp (weightedAmp y (poly 2)) ≤ (4 / s) * xNorm 2 y
  exact (mul_le_mul_of_nonneg_left hNorm (inv_nonneg.mpr hs.le)).trans_eq (by
    rw [div_eq_mul_inv]
    ring)

end QG.Scalar.Dynamics.Einstein
