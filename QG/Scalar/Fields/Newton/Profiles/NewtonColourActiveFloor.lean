import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicGraphStage

/-! The dyadic second-energy floor eventually exceeds the active profile threshold. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The active threshold lies strictly below the second-energy floor at every late stage. -/
theorem newton_colour_active_floor {δ a b : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ j : ℝ in atTop,
      δ ^ 2 * j ^ (-1 / 4 : ℝ) <
        a * (b ^ 2 * j ^ (-1 / 8 : ℝ) / (24 * wickVertexDyadicStageLength j) ^ 2) := by
  have hcost : 0 < 192 * δ ^ 2 := by positivity
  have hsmall : Tendsto (fun j : ℝ =>
      (wickVertexDyadicStageLength j * (Real.sqrt 3 * j ^ (-1 / 16 : ℝ))) ^ 2)
      atTop (𝓝 0) := by
    simpa only [pow_one, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (wickVertexDyadic_graphStage_tendsto 1).pow 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hsmall.eventually_lt_const (div_pos (mul_pos ha (pow_pos hb 2)) hcost)]
    with j hj hsmall_j
  have hj_pos : 0 < j := zero_lt_one.trans_le hj
  have hlog := Real.log_nonneg hj
  have hlength : 0 < wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  have hpow_eighth : (j ^ (-1 / 16 : ℝ)) ^ 2 = j ^ (-1 / 8 : ℝ) := by
    rw [← Real.rpow_mul_natCast hj_pos.le]
    norm_num
  have hpow_quarter : (j ^ (-1 / 8 : ℝ)) ^ 2 = j ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_mul_natCast hj_pos.le]
    norm_num
  have hbound := (lt_div_iff₀ hcost).1 hsmall_j
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hpow_eighth] at hbound
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (by positivity : 0 < (24 * wickVertexDyadicStageLength j) ^ 2)).2
  rw [← hpow_quarter]
  calc
    _ = (wickVertexDyadicStageLength j ^ 2 * (3 * j ^ (-1 / 8 : ℝ)) * (192 * δ ^ 2)) *
        j ^ (-1 / 8 : ℝ) := by ring
    _ < (a * b ^ 2) * j ^ (-1 / 8 : ℝ) :=
      mul_lt_mul_of_pos_right hbound (Real.rpow_pos_of_pos hj_pos _)
    _ = _ := by ring

end QG.Scalar.Fields
