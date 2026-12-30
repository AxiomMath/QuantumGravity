import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radius and normalization estimates for the broad sandwich. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 800000

theorem broad_sandwich_rate :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ ∀ {R s : ℝ},
      1 ≤ R → R ≤ L^(41/100 : ℝ) → L^(98/100 : ℝ) ≤ s →
      let R' := max R (L/s)
      let κ := L^(11/1000 : ℝ)*R'^(1/2 : ℝ)
      let A := L^(1/1000 : ℝ)
      let l := L/κ
      1 ≤ R' ∧ R' ≤ L^(41/100 : ℝ) ∧ 1 ≤ L/R' ∧ L/R' ≤ s ∧
        1 ≤ κ ∧ 1 ≤ l ∧ 1 ≤ A ∧ L^(-2966/1000 : ℝ)*R'^(3/2 : ℝ) ≤ A*(l⁻¹)^3 ∧
        κ^2*(100*A^3/l) ≤ L^(-933/1000 : ℝ)*R^(3/2 : ℝ) ∧
        L^(-97/100 : ℝ)*R'^(3/2 : ℝ)*A ≤ L^(-939/1000 : ℝ)*R^(3/2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).eventually_ge_atTop 100]
    with L hL hHundred
  refine ⟨hL, ?_⟩
  intro R s hR hRMax hs R' κ A l
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hs₀ : 0 < s := (Real.rpow_pos_of_pos hL₀ _).trans_le hs
  have hRatio : L/s ≤ L^(2/100 : ℝ) := calc
    _ ≤ L/L^(98/100 : ℝ) := div_le_div_of_nonneg_left hL₀.le (by positivity) hs
    _ = L^(1 : ℝ)/L^(98/100 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hL₀]; norm_num
  have hR' : 1 ≤ R' := hR.trans (le_max_left _ _)
  have hR'₀ := zero_lt_one.trans_le hR'
  have hR'Max : R' ≤ L^(41/100 : ℝ) :=
    max_le hRMax (hRatio.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)))
  have hR'L : R' ≤ L := calc
    _ ≤ L^(41/100 : ℝ) := hR'Max
    _ ≤ L^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = _ := Real.rpow_one L
  have hRL : R' ≤ L^(2/100 : ℝ)*R :=
    max_le (le_mul_of_one_le_left hR₀ (Real.one_le_rpow hL (by norm_num)))
      (hRatio.trans (le_mul_of_one_le_right (by positivity) hR))
  have hRPower : R'^(3/2 : ℝ) ≤ L^(3/100 : ℝ)*R^(3/2 : ℝ) := calc
    _ ≤ (L^(2/100 : ℝ)*R)^(3/2 : ℝ) := Real.rpow_le_rpow hR'₀.le hRL (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hR₀, ← Real.rpow_mul hL₀.le]
      norm_num
  have hκ : 1 ≤ κ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hL (by norm_num)) (Real.one_le_rpow hR' (by norm_num))
  have hκL : κ ≤ L := calc
    _ ≤ L^(11/1000 : ℝ)*(L^(41/100 : ℝ))^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR'₀.le hR'Max (by norm_num)) (by positivity)
    _ = L^(216/1000 : ℝ) := by rw [← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]; norm_num
    _ ≤ L^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = _ := Real.rpow_one L
  have hκCube : κ^3 = L^(33/1000 : ℝ)*R'^(3/2 : ℝ) := by
    dsimp only [κ]
    rw [mul_pow, ← Real.rpow_mul_natCast hL₀.le, ← Real.rpow_mul_natCast hR'₀.le]
    norm_num
  have hInv : l⁻¹ = L^(-1 : ℝ)*κ := by
    dsimp only [l]
    rw [inv_div, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
  refine ⟨hR', hR'Max, (one_le_div hR'₀).mpr hR'L, ?_, hκ,
    (one_le_div (zero_lt_one.trans_le hκ)).mpr hκL, Real.one_le_rpow hL (by norm_num), ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hR'₀).mpr
    rw [mul_comm s R']
    exact (div_le_iff₀ hs₀).mp (le_max_right R (L/s))
  · apply le_of_eq
    calc
      _ = (L^(1/1000 : ℝ)*L^(-3 : ℝ)*L^(33/1000 : ℝ))*R'^(3/2 : ℝ) := by
        rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
        norm_num
      _ = _ := by
        rw [hInv, mul_pow, ← Real.rpow_mul_natCast hL₀.le, hκCube]
        dsimp only [A]
        norm_num
        ring
  · calc
      _ = 100*(A^3*L^(-1 : ℝ)*κ^3) := by rw [div_eq_mul_inv, hInv]; ring
      _ = 100*(L^(3/1000 : ℝ)*L^(-1 : ℝ)*L^(33/1000 : ℝ))*R'^(3/2 : ℝ) := by
        dsimp only [A]
        rw [hκCube, ← Real.rpow_mul_natCast hL₀.le]
        norm_num
        ring
      _ = (100*L^(-964/1000 : ℝ))*R'^(3/2 : ℝ) := by
        rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
        norm_num
      _ ≤ (L^(1/1000 : ℝ)*L^(-964/1000 : ℝ))*(L^(3/100 : ℝ)*R^(3/2 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hHundred (by positivity)) hRPower
          (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add hL₀, ← Real.rpow_add hL₀]
        norm_num
  · calc
      _ ≤ L^(-97/100 : ℝ)*(L^(3/100 : ℝ)*R^(3/2 : ℝ))*A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRPower (by positivity))
          (by dsimp only [A]; positivity)
      _ = (L^(-97/100 : ℝ)*L^(3/100 : ℝ)*A)*R^(3/2 : ℝ) := by ring
      _ = _ := by dsimp only [A]; rw [← Real.rpow_add hL₀, ← Real.rpow_add hL₀]; norm_num

end QG.Scalar.Dynamics.Radiation
