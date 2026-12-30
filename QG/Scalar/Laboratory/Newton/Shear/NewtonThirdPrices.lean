import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Power bounds for the third-variation cuts in the colour and signed middle steps. -/

open Filter

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem third_rpow_le_div {L a b c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (h : c ≤ L ^ (b - a)) : L ^ a ≤ L ^ b / c := by
  apply (le_div_iff₀' hc).mpr
  calc
    c * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right h (by positivity)
    _ = L ^ b := by rw [← Real.rpow_add hL, sub_add_cancel]

/-- The colour step pays the graph price and the order-70 cut tail uniformly
up to the quarter-power graph ceiling. -/
theorem newton_third_colour :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℝ}, 0 ≤ N → N ≤ L ^ (1 / 4 : ℝ) →
      let r := L ^ (1 / 320 : ℝ)
      let A := L⁻¹ * N / 64
      1 ≤ r ∧ r ^ (320 : ℝ) * A ≤ N ∧ N ≤ L / 2 ∧
        2 * L ^ (-17 / 16 : ℝ) + (r ^ (70 : ℝ))⁻¹ * A ≤ L ^ (-31 / 32 : ℝ) / 8 := by
  have hLinear := tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)
  have hRemainder := tendsto_rpow_atTop (show (0 : ℝ) < 3 / 32 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLinear.eventually_ge_atTop 2,
    hRemainder.eventually_ge_atTop 32] with L hL hTwo hThirtyTwo
  intro N hN₀ hN r A
  have hL₀ := zero_lt_one.trans_le hL
  have hr320 : r ^ (320 : ℝ) = L := by
    change (L ^ (1 / 320 : ℝ)) ^ (320 : ℝ) = L
    rw [← Real.rpow_mul hL₀.le, show (1 / 320 : ℝ) * 320 = 1 by norm_num, Real.rpow_one]
  have hr70 : (r ^ (70 : ℝ))⁻¹ = L ^ (-7 / 32 : ℝ) := by
    change ((L ^ (1 / 320 : ℝ)) ^ (70 : ℝ))⁻¹ = _
    rw [← Real.rpow_mul hL₀.le, ← Real.rpow_neg hL₀.le]
    congr 1
    norm_num
  have hLinearBound : L ^ (1 / 4 : ℝ) ≤ L / 2 := by
    have h : L ^ (1 / 4 : ℝ) ≤ L ^ (1 : ℝ) / 2 := by
      apply third_rpow_le_div hL₀ (by norm_num)
      convert hTwo using 1
      norm_num
    simpa only [Real.rpow_one] using h
  have hRemainderBound : L ^ (-17 / 16 : ℝ) ≤ L ^ (-31 / 32 : ℝ) / 32 := by
    apply third_rpow_le_div hL₀ (by norm_num)
    convert hThirtyTwo using 1
    norm_num
  refine ⟨Real.one_le_rpow hL (by norm_num), ?_, hN.trans hLinearBound, ?_⟩
  · rw [hr320]
    change L * (L⁻¹ * N / 64) ≤ N
    rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ hL₀.ne', one_mul]
    exact div_le_self hN₀ (by norm_num)
  · have hTail : (r ^ (70 : ℝ))⁻¹ * A ≤ L ^ (-31 / 32 : ℝ) / 64 := calc
      _ ≤ (r ^ (70 : ℝ))⁻¹ * (L⁻¹ * L ^ (1 / 4 : ℝ) / 64) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by norm_num))
          (by positivity)
      _ = _ := by
        rw [hr70, ← Real.rpow_neg_one L, ← mul_div_assoc, ← Real.rpow_add hL₀,
          ← Real.rpow_add hL₀]
        congr 2
        norm_num
    have hWeight : 0 ≤ L ^ (-31 / 32 : ℝ) := by positivity
    linarith only [hRemainderBound, hTail, hWeight]

/-- The signed middle step pays the graph price and the order-40 cut tail
using the propagated graph ceiling at exponent `3/32`. -/
theorem newton_third_middle :
    ∀ᶠ L : ℝ in atTop, ∀ {N D : ℝ}, 0 ≤ N →
      N ≤ (1 + L ^ (1 / (16 * 320) : ℝ)) ^ (320 : ℝ) * D → D ≤ L ^ (1 / 64 : ℝ) →
      let r := L ^ (1 / 336 : ℝ)
      let A := L ^ (-63 / 64 : ℝ) * N
      1 ≤ r ∧ r ^ (320 : ℝ) * A ≤ N ∧ N ≤ L / 20 ∧
        L ^ (-2 : ℝ) + L⁻¹ * ((r ^ (40 : ℝ))⁻¹ * A) ≤ L ^ (-255 / 128 : ℝ) := by
  have hGrowth := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 64 by norm_num)
  have hLinear := tendsto_rpow_atTop (show (0 : ℝ) < 29 / 32 by norm_num)
  have hRemainder := tendsto_rpow_atTop (show (0 : ℝ) < 1 / 128 by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrowth.eventually_ge_atTop (2 ^ (320 : ℝ)),
    hLinear.eventually_ge_atTop 20, hRemainder.eventually_ge_atTop 2]
    with L hL hGrowthBound hTwenty hTwo
  intro N D hN₀ hN hD r A
  have hL₀ := zero_lt_one.trans_le hL
  let s : ℝ := 1 / (16 * 320)
  have hGraph : N ≤ L ^ (3 / 32 : ℝ) := calc
    _ ≤ (1 + L ^ s) ^ (320 : ℝ) * D := hN
    _ ≤ (1 + L ^ s) ^ (320 : ℝ) * L ^ (1 / 64 : ℝ) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ (2 * L ^ s) ^ (320 : ℝ) * L ^ (1 / 64 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      linarith only [Real.one_le_rpow hL (show 0 ≤ s by norm_num [s])]
    _ = 2 ^ (320 : ℝ) * L ^ (1 / 16 : ℝ) * L ^ (1 / 64 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hL₀.le s),
        ← Real.rpow_mul hL₀.le, show s * (320 : ℝ) = 1 / 16 by norm_num [s]]
    _ ≤ L ^ (1 / 64 : ℝ) * L ^ (1 / 16 : ℝ) * L ^ (1 / 64 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGrowthBound (by positivity))
        (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
      congr 1
      norm_num
  have hr320 : r ^ (320 : ℝ) = L ^ (20 / 21 : ℝ) := by
    change (L ^ (1 / 336 : ℝ)) ^ (320 : ℝ) = _
    rw [← Real.rpow_mul hL₀.le]
    congr 1
    norm_num
  have hr40 : (r ^ (40 : ℝ))⁻¹ = L ^ (-5 / 42 : ℝ) := by
    change ((L ^ (1 / 336 : ℝ)) ^ (40 : ℝ))⁻¹ = _
    rw [← Real.rpow_mul hL₀.le, ← Real.rpow_neg hL₀.le]
    congr 1
    norm_num
  have hLinearBound : L ^ (3 / 32 : ℝ) ≤ L / 20 := by
    have h : L ^ (3 / 32 : ℝ) ≤ L ^ (1 : ℝ) / 20 := by
      apply third_rpow_le_div hL₀ (by norm_num)
      convert hTwenty using 1
      norm_num
    simpa only [Real.rpow_one] using h
  refine ⟨Real.one_le_rpow hL (by norm_num), ?_, hGraph.trans hLinearBound, ?_⟩
  · rw [hr320]
    change L ^ (20 / 21 : ℝ) * (L ^ (-63 / 64 : ℝ) * N) ≤ N
    rw [← mul_assoc, ← Real.rpow_add hL₀]
    exact mul_le_of_le_one_left hN₀ (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
  · have hTail : L⁻¹ * ((r ^ (40 : ℝ))⁻¹ * A) ≤ L ^ (-2 : ℝ) := calc
      _ ≤ L⁻¹ * ((r ^ (40 : ℝ))⁻¹ * (L ^ (-63 / 64 : ℝ) * L ^ (3 / 32 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGraph (by positivity))
            (by positivity)) (by positivity)
      _ = L ^ (-2701 / 1344 : ℝ) := by
        rw [hr40, ← Real.rpow_neg_one L, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀,
          ← Real.rpow_add hL₀]
        congr 1
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hRemainderBound : L ^ (-2 : ℝ) ≤ L ^ (-255 / 128 : ℝ) / 2 := by
      apply third_rpow_le_div hL₀ (by norm_num)
      convert hTwo using 1
      norm_num
    linarith only [hTail, hRemainderBound]

end QG.Scalar.Laboratory
