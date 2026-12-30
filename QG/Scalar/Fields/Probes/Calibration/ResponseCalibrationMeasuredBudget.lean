import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMeasuredTail

/-! Spend the measured coefficient tolerance before summing fixed shifts. -/

noncomputable section

namespace QG.Scalar.Fields

private theorem dividedCount_sqrt_prod_le {d : ℕ} (n : Fin d → ℕ) {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hn : ∀ i, (n i : ℝ) ≤ (M*r)^2) :
    Real.sqrt (∏ i, (n i : ℝ) / r^2) ≤ M^d := by
  rw [Real.sqrt_prod _ (fun _ _ => by positivity)]
  calc
    _ ≤ ∏ _ : Fin d, M := by
      refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ => ?_
      rw [← Real.sqrt_sq hM]
      apply Real.sqrt_le_sqrt
      apply (div_le_iff₀ (pow_pos hr _)).mpr
      simpa only [mul_pow] using hn i
    _ = _ := by simp

/-- A common stage bound on the divided counts makes the measured error
arbitrarily small times the two endpoint norms, uniformly in the spectator. -/
theorem responseCalibration_measured_count_budget {k l : ℕ} (hdeg : k + l = 5)
    (nx : Fin k → ℕ) (ny : Fin l → ℕ) {r M δ X Y : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : ∀ i, (nx i : ℝ) ≤ (M*r)^2) (hy : ∀ i, (ny i : ℝ) ≤ (M*r)^2) :
    δ * ((Real.sqrt (∏ i, (nx i : ℝ) / r^2) * X) *
      (Real.sqrt (∏ i, (ny i : ℝ) / r^2) * Y)) ≤ (δ * M^5) * (X * Y) := by
  have h := mul_le_mul
    (mul_le_mul_of_nonneg_right (dividedCount_sqrt_prod_le nx hr hM hx) hX)
    (mul_le_mul_of_nonneg_right (dividedCount_sqrt_prod_le ny hr hM hy) hY)
    (mul_nonneg (Real.sqrt_nonneg _) hY) (mul_nonneg (pow_nonneg hM _) hX)
  refine (mul_le_mul_of_nonneg_left h hδ).trans_eq ?_
  rw [← hdeg, pow_add]
  ring

end QG.Scalar.Fields
