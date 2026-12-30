import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Interpolation of the tangent bound at active and far shells. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- The weighted estimate and the scale estimate give the square-root decay
in the ratio of the two scales. -/
theorem broad_tangent_interpolation {l s d u z A : ℝ}
    (hl : 1 ≤ l) (hs : 0 < s) (hd : 0 ≤ d) (hu : 1 ≤ u) (hz : 1 ≤ z) (hA : 1 ≤ A)
    (hD : d / l ≤ A) (hW : (1 + 6 * l / s) ^ 2 * d ≤ l * (144 * z) ^ 2 * A) :
    let m := Real.sqrt (min (l / s) (s / l))
    (d / s ≤ A * z * (u ^ (1 / 8 : ℝ))⁻¹ →
      z ^ 124 * (u ^ (1 / 64 : ℝ)) ^ 2 * (d / s) ≤
        144 * A * z ^ 126 * (u ^ (1 / 32 : ℝ))⁻¹ * m) ∧
    (l ^ (102 / 100 : ℝ) ≤ s →
      z ^ 122 * (d / s) ≤ A * z ^ 122 * (l ^ (1 / 100 : ℝ))⁻¹ * m) := by
  intro m
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hu₀ : 0 < u := zero_lt_one.trans_le hu
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  have hmSq : m ^ 2 = min (l / s) (s / l) := Real.sq_sqrt (by positivity)
  have hScale : d / s ≤ A * (l / s) := by
    calc
      _ = (d / l) * (l / s) := by field_simp [hl₀.ne', hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)
  constructor
  · intro hActive
    have hCut : (l / s) ^ 2 * d ≤ l * (144 * z) ^ 2 * A := by
      apply le_trans _ hW
      apply mul_le_mul_of_nonneg_right _ hd
      apply pow_le_pow_left₀ (by positivity)
      rw [mul_div_assoc]
      linarith only [div_nonneg hl₀.le hs.le]
    have hBelow : d / s ≤ (144 * z) ^ 2 * A * (s / l) := by
      apply le_of_mul_le_mul_left _ (show 0 < l ^ 2 / s by positivity)
      calc
        _ = (l / s) ^ 2 * d := by ring
        _ ≤ l * (144 * z) ^ 2 * A := hCut
        _ = _ := by field_simp [hl₀.ne', hs.ne']
    have hAbove : d / s ≤ (144 * z) ^ 2 * A * (l / s) := by
      have hFactor : 1 ≤ (144 * z) ^ 2 := one_le_pow₀ (by linarith only [hz])
      exact hScale.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA₀ hFactor)
        (by positivity))
    have hWindow : d / s ≤ (144 * z) ^ 2 * A * m ^ 2 := by
      rw [hmSq, mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hAbove hBelow
    have hActive' : d / s ≤ A * z ^ 2 * (u ^ (1 / 8 : ℝ))⁻¹ := by
      have hStage : z ≤ z ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right hz₀ hz
      exact hActive.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hStage hA₀) (by positivity))
    have hUSquare : ((u ^ (1 / 16 : ℝ))⁻¹) ^ 2 = (u ^ (1 / 8 : ℝ))⁻¹ := by
      rw [inv_pow, pow_two, ← Real.rpow_add hu₀]
      norm_num
    have hGeometric : d / s ≤ 144 * A * z ^ 2 * (u ^ (1 / 16 : ℝ))⁻¹ * m := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).1
      calc
        _ ≤ ((144 * z) ^ 2 * A * m ^ 2) * (A * z ^ 2 * (u ^ (1 / 8 : ℝ))⁻¹) := by
          rw [pow_two (d / s)]
          exact mul_le_mul hWindow hActive' (by positivity) (by positivity)
        _ = _ := by rw [← hUSquare]; ring
    have hDecay : (u ^ (1 / 64 : ℝ)) ^ 2 * (u ^ (1 / 16 : ℝ))⁻¹ =
        (u ^ (1 / 32 : ℝ))⁻¹ := by
      rw [pow_two, ← Real.rpow_add hu₀, ← Real.rpow_neg hu₀.le (1 / 16),
        ← Real.rpow_add hu₀, ← Real.rpow_neg hu₀.le (1 / 32)]
      norm_num
    calc
      _ ≤ z ^ 124 * (u ^ (1 / 64 : ℝ)) ^ 2 *
          (144 * A * z ^ 2 * (u ^ (1 / 16 : ℝ))⁻¹ * m) :=
        mul_le_mul_of_nonneg_left hGeometric (by positivity)
      _ = 144 * A * z ^ 126 * ((u ^ (1 / 64 : ℝ)) ^ 2 * (u ^ (1 / 16 : ℝ))⁻¹) * m := by ring
      _ = _ := by rw [hDecay]
  · intro hFar
    have hPowerScale : l ≤ l ^ (102 / 100 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (1 : ℝ) ≤ 102 / 100)
    have hls : l ≤ s := hPowerScale.trans hFar
    have hMin : min (l / s) (s / l) = l / s :=
      min_eq_left (((div_le_one hs).2 hls).trans ((one_le_div hl₀).2 hls))
    have hFarDecay : m ≤ (l ^ (1 / 100 : ℝ))⁻¹ := by
      have hPower : l / l ^ (102 / 100 : ℝ) = l ^ (-2 / 100 : ℝ) := by
        calc
          _ = l ^ (1 : ℝ) / l ^ (102 / 100 : ℝ) := by rw [Real.rpow_one]
          _ = l ^ (1 - 102 / 100 : ℝ) := (Real.rpow_sub hl₀ _ _).symm
          _ = _ := by norm_num
      calc
        m = Real.sqrt (l / s) := by
          change Real.sqrt (min (l / s) (s / l)) = _
          rw [hMin]
        _ ≤ Real.sqrt (l / l ^ (102 / 100 : ℝ)) := Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_left hl₀.le (Real.rpow_pos_of_pos hl₀ _) hFar)
        _ = _ := by
          rw [hPower, Real.sqrt_eq_rpow, ← Real.rpow_mul hl₀.le, ← Real.rpow_neg hl₀.le]
          norm_num
    calc
      _ ≤ z ^ 122 * (A * (l / s)) := mul_le_mul_of_nonneg_left hScale (by positivity)
      _ = A * z ^ 122 * (m * m) := by rw [← pow_two m, hmSq, hMin]; ring
      _ ≤ A * z ^ 122 * ((l ^ (1 / 100 : ℝ))⁻¹ * m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFarDecay hm₀) (by positivity)
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
