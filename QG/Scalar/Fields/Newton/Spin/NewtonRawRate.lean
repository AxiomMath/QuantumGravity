import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The raw comparison rate under the calibration-onset budget. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The onset bound controls the comparison uniformly with any fixed
nonnegative multiplier on the inverse-radius error. -/
theorem newton_raw_rate_mul {A B K : ℝ} (hA : 0 < A) (hB : 1 ≤ B) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ r C : ℝ, 0 < r → 0 < C →
      L ≤ A * r → r ≤ B * L → C ^ 8192 ≤ r →
      C / r * K + (C + C) * (L ^ 10)⁻¹ ≤ L ^ (-1 + 5 / 4096 : ℝ) := by
  let scale := B ^ (1 / 8192 : ℝ)
  let fixed := scale * (A * K + 2)
  have hPower := tendsto_rpow_atTop (by norm_num : 0 < (9 / 8192 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hPower.eventually_ge_atTop fixed] with L hL hFixed
  intro r C hr hC hAr hrB hOnset
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hBnonneg : 0 ≤ B := zero_le_one.trans hB
  let p := L ^ (1 / 8192 : ℝ)
  have hCost : C ≤ scale * p := calc
    _ = (C ^ 8192) ^ (1 / 8192 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC.le]
      norm_num
    _ ≤ (B * L) ^ (1 / 8192 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (hOnset.trans hrB) (by norm_num)
    _ = _ := Real.mul_rpow hBnonneg hLpos.le
  have hRadius : r⁻¹ ≤ A * L⁻¹ := calc
    _ ≤ (L / A)⁻¹ := inv_anti₀ (div_pos hLpos hA)
      ((div_le_iff₀ hA).mpr (by simpa [mul_comm] using hAr))
    _ = _ := by rw [inv_div, div_eq_mul_inv]
  have hPowerTen : (L ^ 10)⁻¹ ≤ L⁻¹ := inv_anti₀ hLpos (by
    simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : (1 : ℕ) ≤ 10))
  calc
    C / r * K + (C + C) * (L ^ 10)⁻¹
      ≤ (scale * p) * (A * L⁻¹) * K + (scale * p + scale * p) * L⁻¹ := by
        rw [div_eq_mul_inv]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul hCost hRadius (by positivity) (by positivity)) hK)
          (mul_le_mul (add_le_add hCost hCost) hPowerTen (by positivity) (by positivity))
    _ = fixed * (p * L⁻¹) := by dsimp only [fixed]; ring
    _ ≤ L ^ (9 / 8192 : ℝ) * (p * L⁻¹) := mul_le_mul_of_nonneg_right hFixed (by positivity)
    _ = _ := by
      dsimp only [p]
      simp only [← Real.rpow_neg_one, ← Real.rpow_add hLpos]
      norm_num

/-- The raw rate with the sixteenth power of the upper radius factor. -/
theorem newton_raw_rate {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    ∀ᶠ L : ℝ in atTop, ∀ r C : ℝ, 0 < r → 0 < C →
      L ≤ A * r → r ≤ B * L → C ^ 8192 ≤ r →
      C / r * B ^ 16 + (C + C) * (L ^ 10)⁻¹ ≤ L ^ (-1 + 5 / 4096 : ℝ) :=
  newton_raw_rate_mul hA hB (pow_nonneg (zero_le_one.trans hB) 16)

end QG.Scalar.Fields
