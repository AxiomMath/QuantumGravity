import QG.Scalar.Integration.SlowRows.RegisteredSlowCorrection
import QG.Oscillator.Ladders

/-! Occupation price of the three creators after one local removal. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open Oscillator
open ScalarModel.BH (r)

set_option autoImplicit false

/-- If the local count before the removal was `level a + 1`, this weight
restores the removed occupation and adds the two prescribed quanta. -/
def slowMiddleWeight {d : ℕ} (k M : ℕ) (q j l : Fin d) (a : Occupation d) : ℝ :=
  slowMultiplier k M (level a + 1) / ((level a : ℝ) + 1) *
    Real.sqrt ((a q : ℝ) + 1) *
    Real.sqrt (((a + step q) l : ℝ) + 1) *
    Real.sqrt (((a + step q + step l) j : ℝ) + 1)

/-- The division by the original occupation leaves a square-root cost. -/
theorem slowMiddleWeight_abs_le {d : ℕ} (k M : ℕ) (q j l : Fin d) (a : Occupation d) :
    |slowMiddleWeight k M q j l a| ≤
      4 * |slowMultiplier k M (level a + 1)| * Real.sqrt ((level a : ℝ) + 1) := by
  let n : ℝ := (level a : ℝ) + 1
  let g := |slowMultiplier k M (level a + 1)|
  have hn : 0 < n := by dsimp [n]; positivity
  have hn₁ : 1 ≤ n := by dsimp [n]; linarith [Nat.cast_nonneg (α := ℝ) (level a)]
  have hq : (a q : ℝ) + 1 ≤ n :=
    add_le_add_left (Nat.cast_le.mpr (occupation_le_level a q)) 1
  have hl : ((a + step q) l : ℝ) ≤ n := by
    dsimp [n]
    exact_mod_cast (occupation_le_level (a + step q) l).trans_eq (level_add_step a q)
  have hj : ((a + step q + step l) j : ℝ) ≤ n + 1 := by
    simpa only [level_add_step, Nat.cast_add, Nat.cast_one] using
      (show (((a + step q + step l) j : ℕ) : ℝ) ≤ (level (a + step q + step l) : ℝ)
        from Nat.cast_le.mpr (occupation_le_level _ _))
  have hFour : Real.sqrt (4 * n) = 2 * Real.sqrt n := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hL : Real.sqrt (((a + step q) l : ℝ) + 1) ≤ 2 * Real.sqrt n :=
    (Real.sqrt_le_sqrt (show ((a + step q) l : ℝ) + 1 ≤ 4 * n by linarith)).trans_eq hFour
  have hJ : Real.sqrt (((a + step q + step l) j : ℝ) + 1) ≤ 2 * Real.sqrt n :=
    (Real.sqrt_le_sqrt (show ((a + step q + step l) j : ℝ) + 1 ≤ 4 * n by linarith)).trans_eq hFour
  simp only [slowMiddleWeight, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (show 0 < (level a : ℝ) + 1 from hn)]
  change g / n * _ * _ * _ ≤ 4 * g * Real.sqrt n
  have hg : 0 ≤ g := abs_nonneg _
  calc
    _ ≤ g / n * Real.sqrt n * (2 * Real.sqrt n) * (2 * Real.sqrt n) := by gcongr
    _ = 4 * g / n * (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
    _ = _ := by
      rw [Real.sq_sqrt hn.le]
      field_simp

/-- One bound independent of the occupation dimension and the three modes. -/
def slowMiddlePrice (k M : ℕ) : ℝ :=
  8 * (Real.sqrt (M : ℝ) + ((k : ℝ) + 1) * (r k) ^ (1/512 : ℝ))

theorem slowMiddlePrice_nonneg (k M : ℕ) : 0 ≤ slowMiddlePrice k M := by
  unfold slowMiddlePrice r
  positivity

theorem slowMiddleWeight_abs_le_price {d : ℕ} (k M : ℕ) (q j l : Fin d)
    (a : Occupation d) (ha : level a + 1 ≤ M) :
    |slowMiddleWeight k M q j l a| ≤ slowMiddlePrice k M := by
  let P := (r k) ^ (1/512 : ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow (by unfold r; exact one_le_pow₀ (by norm_num))
    (by norm_num)
  have hK : 0 ≤ (k : ℝ) + 1 := by positivity
  have hProd : 0 ≤ ((k : ℝ) + 1) * P := mul_nonneg hK (zero_le_one.trans hP)
  refine (slowMiddleWeight_abs_le k M q j l a).trans ?_
  change _ ≤ 8 * (Real.sqrt (M : ℝ) + ((k : ℝ) + 1) * P)
  by_cases h : k / 512 < level a + 1
  · rw [slowMultiplier_eq_one_of_lt h, abs_one, mul_one]
    have hS : Real.sqrt ((level a : ℝ) + 1) ≤ Real.sqrt (M : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast ha)
    linarith [Real.sqrt_nonneg (M : ℝ)]
  · have hLevel : level a ≤ k := by
      have hCap := Nat.div_le_self k 512
      omega
    have hS : Real.sqrt ((level a : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have hx : 1 ≤ (level a : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (level a)]
      have hroot : Real.sqrt ((level a : ℝ) + 1) ≤ (level a : ℝ) + 1 := by
        apply (Real.sqrt_le_iff).2
        constructor
        · positivity
        · nlinarith [mul_nonneg (show 0 ≤ (level a : ℝ) + 1 by positivity)
            (sub_nonneg.mpr hx)]
      exact hroot.trans (add_le_add_left (Nat.cast_le.mpr hLevel) 1)
    have hG : |slowMultiplier k M (level a + 1)| ≤ 2 * P :=
      (slowMultiplier_abs_le k M _).trans (by linarith)
    calc
      _ ≤ 4 * (2 * P) * ((k : ℝ) + 1) := by gcongr
      _ = 8 * (((k : ℝ) + 1) * P) := by ring
      _ ≤ _ := by linarith [Real.sqrt_nonneg (M : ℝ)]

end QG.Scalar.Integration.RegisteredSplitting
