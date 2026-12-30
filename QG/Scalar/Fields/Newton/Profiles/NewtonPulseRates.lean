import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar rates for the transfer of the order-sixteen pulse tail. -/

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The occupation cutoff costs four powers of the scale in the
order-sixteen tail. The remaining decay absorbs the fixed coefficients
in both the tail bound and the squared first-graph estimate. -/
theorem newton_pulse_rates {K A C : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ M d y z : ℝ,
      0 ≤ M → M ≤ L ^ (1 / 4 : ℝ) → 0 ≤ d → 0 ≤ z →
      d ≤ K * (L ^ 16)⁻¹ * (1 + M) ^ 16 * z →
      y ^ 2 ≤ A * d * (C * L ^ 3 * z) →
      d ≤ (L ^ 10)⁻¹ * z ∧ y ≤ (L ^ 4)⁻¹ * z := by
  let price := K * (2 : ℝ) ^ 16
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop price,
    eventually_ge_atTop (A * C * price)] with L hL hPrice hGraphPrice
  intro M d y z hM hQuarter _hd hz hTail hGraph
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hCutoff : 1 + M ≤ 2 * L ^ (1 / 4 : ℝ) := by
    rw [two_mul]
    exact add_le_add (Real.one_le_rpow hL (by norm_num)) hQuarter
  have hPower : (1 + M) ^ 16 ≤ (2 : ℝ) ^ 16 * L ^ 4 := calc
    _ ≤ (2 * L ^ (1 / 4 : ℝ)) ^ 16 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one hM) hCutoff _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hLpos.le,
        show (1 / 4 : ℝ) * (16 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  have hSharpTail : d ≤ price * (L ^ 12)⁻¹ * z := calc
    d ≤ K * (L ^ 16)⁻¹ * (1 + M) ^ 16 * z := hTail
    _ ≤ K * (L ^ 16)⁻¹ * ((2 : ℝ) ^ 16 * L ^ 4) * z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by positivity)) hz
    _ = _ := by
      dsimp only [price]
      field_simp [hLpos.ne']
  have hLSquare : L ≤ L ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hL hLpos.le
  refine ⟨?_, le_of_sq_le_sq ?_ (by positivity)⟩
  · calc
      d ≤ price * (L ^ 12)⁻¹ * z := hSharpTail
      _ ≤ L ^ 2 * (L ^ 12)⁻¹ * z :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hPrice.trans hLSquare) (by positivity)) hz
      _ = (L ^ 10)⁻¹ * z := by
        field_simp [hLpos.ne']
  · calc
      y ^ 2 ≤ A * d * (C * L ^ 3 * z) := hGraph
      _ ≤ A * (price * (L ^ 12)⁻¹ * z) * (C * L ^ 3 * z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSharpTail hA) (by positivity)
      _ = (A * C * price) * ((L ^ 9)⁻¹ * z ^ 2) := by
        field_simp [hLpos.ne']
      _ ≤ L * ((L ^ 9)⁻¹ * z ^ 2) :=
        mul_le_mul_of_nonneg_right hGraphPrice (by positivity)
      _ = ((L ^ 4)⁻¹ * z) ^ 2 := by
        field_simp [hLpos.ne']

end QG.Scalar.Fields
