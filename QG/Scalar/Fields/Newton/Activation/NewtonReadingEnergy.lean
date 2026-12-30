import QG.Scalar.Fields.Newton.Readings.NewtonReadings

/-! Comparison of the measured centres with the original energy coordinate. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

private theorem energy_density (c : Constants) (f : Amp) (k : Space3) :
    ScalarModel.sq (toEnergy c f) k = c.hbar * ‖k‖ * ScalarModel.sq f k := by
  simp only [toEnergy, weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)), Finset.mul_sum]

theorem newton_reading_energy {c : Constants} {f : Amp} (hE : Amplitude (toEnergy c f))
    {L : ℝ} (hL : 0 < L) (r : ℝ) :
    newtonReading f L r (fun k => c.hbar * ‖k‖) = L / r * normAmp (toEnergy c f)^2 := by
  rw [newtonReading, window_weight_pair, ← energy_annuli_density_norm _ hE, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    dsimp only
    rw [energy_density, newtonPulledWeight, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le]
    field_simp

theorem newton_reading_bound {c : Constants} {f : Amp} (hE : Amplitude (toEnergy c f))
    {L r κ : ℝ} (hL : 0 < L) (hr : 0 < r) {w : Space3 → ℝ} (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) :
    |newtonReading f L r w| ≤ L / r * κ * normAmp (toEnergy c f)^2 := by
  have hI : Integrable (ScalarModel.sq (toEnergy c f)) volume :=
    integrable_finsetSum _ fun j _ => sqInt (hE.1 j)
  rw [newtonReading, window_weight_pair, ← energy_annuli_density_norm _ hE, ← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hI.const_mul _)
  refine ae_of_all _ fun k => ?_
  have hNonneg : 0 ≤ ScalarModel.sq f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hNonneg, energy_density, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((newton_pulled_weight (c := c) hL hr hw hW).2.1 k) hNonneg

end QG.Scalar.Fields
