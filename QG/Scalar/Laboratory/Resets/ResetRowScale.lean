import QG.Scalar.Laboratory.Resets.ResetComovingRows

/-! An inverse-scale bound for the logarithmic contraction envelope. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel

/-- The maintained physical kernel envelope decays at least inversely in
the dilation scale on the full range `L ≥ 1`. The bound is independent of
the regulator, finite prefix, and number of reset angles. -/
theorem resetRowCost_le_invScale (C : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    resetRowCost C L ≤
      (471859200 * ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal * C ^ 2) / L := by
  let X := 2 + 2 * L
  let u := Real.sqrt (Real.sqrt X)
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hX' : 0 ≤ X := zero_le_one.trans hX
  have hu : 0 < u := Real.sqrt_pos.2 (Real.sqrt_pos.2 (zero_lt_one.trans_le hX))
  have hup : u ^ 4 = X := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg X), Real.sq_sqrt hX']
  have hlog : 1 + Real.log X ≤ 4 * u := by
    rw [← hup, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hu]
  have hfour : (1 + Real.log X) ^ 4 ≤ 1024 * L := by
    calc
      _ ≤ (4 * u) ^ 4 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hX]) hlog 4
      _ = 256 * X := by rw [mul_pow, hup]; norm_num
      _ ≤ _ := by dsimp [X]; linarith
  let V := ((volume : Measure Space3) (Metric.closedBall 0 1)).toReal
  have hpos : 0 < L := zero_lt_one.trans_le hL
  change (18432 * V * C ^ 2 * 25 / L ^ 2) * (1 + Real.log X) ^ 4 ≤ _
  refine (mul_le_mul_of_nonneg_left hfour (by positivity)).trans_eq ?_
  change (18432 * V * C ^ 2 * 25 / L ^ 2) * (1024 * L) = 471859200 * V * C ^ 2 / L
  field_simp
  ring

end QG.Scalar.Laboratory
