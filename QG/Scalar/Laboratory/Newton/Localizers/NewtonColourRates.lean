import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Real rate bounds for the three count cutoffs in the Newton colour comparison. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private theorem ceil_price {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) + 1 ≤ 3 * x := by
  linarith only [hx, Nat.ceil_lt_add_one (zero_le_one.trans hx)]

private theorem ceil_ratio {x : ℝ} (hx : 1 ≤ x) :
    (1 + (⌈x⌉₊ : ℝ)) / (1 + (⌈x * x⌉₊ : ℝ)) ≤ 3 / x := by
  rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hx)]
  calc
    _ ≤ (3 * x) * x := mul_le_mul_of_nonneg_right
      (by rw [add_comm 1]; exact ceil_price hx) (zero_le_one.trans hx)
    _ = 3 * (x * x) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Nat.le_ceil (x * x)).trans
      (le_add_of_nonneg_left zero_le_one)) (by norm_num)

/-- The incident truncation and the time-integrated comparison error are
eventually bounded by the required inverse powers at the rounded counts. -/
theorem newton_colour_rates {C R T : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    ∀ᶠ d : ℝ in atTop,
      let a := ⌈d^4⌉₊
      let n := ⌈d^8⌉₊
      let m := ⌈d^16⌉₊
      let e := 2 * Real.exp (-d/2000)
      (e + R * ((1 + (a : ℝ))/(1 + (n : ℝ)))^12 ≤ (d^8)⁻¹) ∧
      (8 * (5 * C * ((m : ℝ) + 1)) * (e + R * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12) * T ≤
        ((d^8)⁻¹)^2) := by
  let B := 2 + R * (3 : ℝ)^12
  have hExp : Tendsto (fun d : ℝ => d^48 * Real.exp (-d/2000)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((48 : ℕ) : ℝ) (1/2000)
      (by norm_num)).congr fun d => ?_
    rw [Real.rpow_natCast, show -(1/2000 : ℝ) * d = -d/2000 by ring]
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop B,
    eventually_ge_atTop (120 * C * T * B), hExp.eventually_le_const zero_lt_one]
    with d hd hB hCost hExp
  intro a n m e
  have hdPos := zero_lt_one.trans_le hd
  have hPow (k : ℕ) : 0 < d^k := pow_pos hdPos k
  have hE : e ≤ 2 / d^48 := by
    have h : Real.exp (-d/2000) ≤ 1 / d^48 :=
      (le_div_iff₀ (hPow 48)).mpr (by rw [mul_comm]; exact hExp)
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have hRatio₁ : (1 + (a : ℝ))/(1 + (n : ℝ)) ≤ 3 / d^4 := by
    simpa only [← pow_add] using (ceil_ratio (one_le_pow₀ hd : 1 ≤ d^4))
  have hRatio₂ : (1 + (n : ℝ))/(1 + (m : ℝ)) ≤ 3 / d^8 := by
    simpa only [← pow_add] using (ceil_ratio (one_le_pow₀ hd : 1 ≤ d^8))
  have hTail (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 3 / d^4) : e + R * p^12 ≤ B / d^48 := by
    calc
      _ ≤ 2 / d^48 + R * (3 / d^4)^12 :=
        add_le_add hE (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp' 12) hR)
      _ = _ := by rw [div_pow, ← pow_mul]; unfold B; ring
  have hTail₁ := hTail _ (by positivity) hRatio₁
  have hTail₂ := hTail _ (by positivity) (hRatio₂.trans
    (div_le_div_of_nonneg_left (by norm_num) (hPow 4) (pow_le_pow_right₀ hd (by decide))))
  constructor
  · refine hTail₁.trans ?_
    rw [← one_div (d^8), div_le_div_iff₀ (hPow 48) (hPow 8), one_mul]
    calc
      B * d^8 ≤ d^40 * d^8 :=
        mul_le_mul_of_nonneg_right (hB.trans (le_self_pow₀ hd (by decide))) (hPow 8).le
      _ = d^48 := by rw [← pow_add]
  · have hCeil : (m : ℝ) + 1 ≤ 3 * d^16 := ceil_price (one_le_pow₀ hd)
    have hFactor : 8 * (5 * C * ((m : ℝ) + 1)) ≤ 8 * (5 * C * (3 * d^16)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCeil (by positivity)) (by norm_num)
    have hError : 0 ≤ e + R * ((1 + (n : ℝ))/(1 + (m : ℝ)))^12 := by dsimp only [e]; positivity
    calc
      _ ≤ 8 * (5 * C * (3 * d^16)) * (B / d^48) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul hFactor hTail₂ hError (by positivity)) hT
      _ = (120 * C * T * B) * d^16 / d^48 := by ring
      _ ≤ d^16 * d^16 / d^48 := (div_le_div_iff_of_pos_right (hPow 48)).mpr
        (mul_le_mul_of_nonneg_right (hCost.trans (le_self_pow₀ hd (by decide))) (hPow 16).le)
      _ = ((d^8)⁻¹)^2 := by
        rw [inv_pow, ← pow_mul, ← one_div, div_eq_div_iff (hPow 48).ne' (hPow 16).ne',
          one_mul, ← pow_add, ← pow_add]

end QG.Scalar.Laboratory
