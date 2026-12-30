import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateClearance
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateSelectedAction

/-! A single paid depth cost for the native launch value, slope and support. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Scalar.Integration

/-- Fixed by the depth template and the prepared energy cap before the
dyadic starts. The last two entries are the complete native value and
slope coefficients before the common physical energy floor. -/
def regularEnergyGateLaunchCost (clear slope value moment edge lower : ℝ) : ℝ :=
  max (4 / clear) (max
    (2 * slope / (edge ^ 2 * lower) * moment)
    (1 + 2 * (value / (edge ^ 2 * lower)) * moment))

theorem regularEnergyGateLaunchCost_nonneg {clear slope value moment edge lower : ℝ}
    (hClear : 0 < clear) :
    0 ≤ regularEnergyGateLaunchCost clear slope value moment edge lower :=
  (div_nonneg (by norm_num) hClear.le).trans (le_max_left _ _)

/-- The fixed cost is paid by the dyadic radius. Hence its inverse
also bounds the native infrared direction inside both the taper
plateau and the probe clearance. -/
theorem regularEnergyGate_launch_budget
    {clear slope value moment edge lower band radius ν : ℝ}
    (hClear : 0 < clear) (hBand : 1 ≤ band) (hRadius : 2 ≤ radius)
    (hν : ν ≤ radius⁻¹)
    (hPaid : regularEnergyGateLaunchCost clear slope value moment edge lower ≤ radius) :
    ν ≤ band / 2 ∧ ν ≤ 1 ∧ 4 * ν ≤ clear ∧
    2 * slope / (edge ^ 2 * lower) * moment ≤ radius ∧
    1 + 2 * (value / (edge ^ 2 * lower)) * moment ≤ radius := by
  have hr : 0 < radius := (by norm_num : (0 : ℝ) < 2).trans_le hRadius
  have hSmall : ν ≤ 2⁻¹ := hν.trans (inv_anti₀ (by norm_num) hRadius)
  have hb : (2 : ℝ)⁻¹ ≤ band / 2 := by linarith only [hBand]
  have hcb : 4 / clear ≤ radius := (le_max_left _ _).trans hPaid
  have hFour : 4 * radius⁻¹ ≤ clear := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hr).2 (by simpa only [mul_comm clear radius]
      using (div_le_iff₀ hClear).mp hcb)
  have hFour' := mul_le_mul_of_nonneg_left hν (by norm_num : 0 ≤ (4 : ℝ))
  have hPrice : max (2 * slope / (edge ^ 2 * lower) * moment)
      (1 + 2 * (value / (edge ^ 2 * lower)) * moment) ≤ radius :=
    (le_max_right _ _).trans hPaid
  exact ⟨hSmall.trans hb, hSmall.trans (by norm_num),
    hFour'.trans hFour, (le_max_left _ _).trans hPrice, (le_max_right _ _).trans hPrice⟩

theorem regularEnergyGate_paid_le_radius {j m : ℕ} {w : ℝ}
    (hw : w ≤ r j ^ ScheduleInputs.exponent m) : w ≤ r j := by
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have he : ScheduleInputs.exponent m ≤ 1 := by
    have hm : 1 ≤ (m : ℝ) + 16 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (div_le_one (zero_lt_one.trans_le (one_le_pow₀ hm))).mpr (one_le_pow₀ hm)
  exact hw.trans (by simpa only [Real.rpow_one]
    using Real.rpow_le_rpow_of_exponent_le hr he)

end QG.Scalar.Fields
