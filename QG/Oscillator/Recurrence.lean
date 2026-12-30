import QG.Oscillator.Radial

/-! Two recurrences for the exact Weyl eigenvalues. Taking one difference
in occupation gives the three-term recurrence in degree. -/

noncomputable section
namespace QG.Oscillator

variable (h : ℝ) (n : ℕ)

private theorem diff_of_skew (k : ℕ)
    (ih : ∀ m : ℕ, ((m : ℝ)+n) * radialEigen h n k (m+1) - m * radialEigen h n k (m-1) =
      (2 * (k : ℝ)+n) * radialEigen h n k m) (m : ℕ) :
    radialEigen h n (k+1) (m+1) - radialEigen h n (k+1) m =
      h * (k+1 : ℝ) * (radialEigen h n k (m+1) + radialEigen h n k m) := by
  have ht := ih (m+1)
  rw [Nat.add_sub_cancel] at ht
  rw [radialEigen, radialEigen, Nat.add_sub_cancel]
  push_cast at ht ⊢
  linear_combination (h/2) * ht + (h/2) * ih m

private theorem weighted_down (k : ℕ)
    (hs : ∀ m : ℕ, radialEigen h n (k+1) (m+1) - radialEigen h n (k+1) m =
      h * (k+1 : ℝ) * (radialEigen h n k (m+1) + radialEigen h n k m)) (m : ℕ) :
    m * (radialEigen h n (k+1) m - radialEigen h n (k+1) (m-1)) =
      m * (h * (k+1 : ℝ) * (radialEigen h n k m + radialEigen h n k (m-1))) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one, hs]

/-- Weighted antisymmetric neighbor identity, including the lowest occupation. -/
theorem radialEigen_skew (k m : ℕ) :
    ((m : ℝ)+n) * radialEigen h n k (m+1) - m * radialEigen h n k (m-1) =
      (2 * (k : ℝ)+n) * radialEigen h n k m := by
  induction k generalizing m with
  | zero => simp [radialEigen]
  | succ k ih =>
    have hs := diff_of_skew h n k ih
    push_cast
    linear_combination ((m : ℝ)+n) * hs m + weighted_down h n k hs m -
      2*((k : ℝ)+1) * radialEigen.eq_2 h n m k

theorem radialEigen_diff (k m : ℕ) :
    radialEigen h n (k+1) (m+1) - radialEigen h n (k+1) m =
      h * (k+1 : ℝ) * (radialEigen h n k (m+1) + radialEigen h n k m) :=
  diff_of_skew h n k (radialEigen_skew h n k) m

theorem radialEigen_recurrence (k m : ℕ) :
    radialEigen h n (k+2) m =
      h * (2 * (m : ℝ) + n) * radialEigen h n (k+1) m +
      h^2 * (k+1 : ℝ) * (k+n : ℝ) * radialEigen h n k m := by
  have hm := weighted_down h n k (radialEigen_diff h n k) m
  rw [radialEigen]
  linear_combination h / 2 * ((m : ℝ)+n) * radialEigen_diff h n k m -
    h/2 * hm + h^2 / 2 * (k+1 : ℝ) * radialEigen_skew h n k m

theorem radialEigen_smul (k m : ℕ) :
    radialEigen h n k m = h ^ k * radialEigen 1 n k m := by
  induction k generalizing m with
  | zero => simp [radialEigen]
  | succ k ih =>
    rw [radialEigen, radialEigen]
    simp only [ih,pow_succ]
    ring

/-- The normalized one-mode powers of (Q²+P²)/ℏ. -/
def modeEigen (k m : ℕ) : ℝ := radialEigen 1 1 k m

@[simp] theorem modeEigen_zero (m : ℕ) : modeEigen 0 m = 1 := rfl

@[simp] theorem modeEigen_one (m : ℕ) : modeEigen 1 m = 2 * (m : ℝ)+1 := by
  simp [modeEigen]

theorem modeEigen_step (k m : ℕ) :
    modeEigen (k+2) m = (2*(m : ℝ)+1)*modeEigen (k+1) m + (k+1 : ℝ)^2*modeEigen k m := by
  simp [modeEigen,radialEigen_recurrence, sq]

theorem modeEigen_diff (k m : ℕ) : modeEigen (k+1) (m+1) - modeEigen (k+1) m =
    (k+1 : ℝ) * (modeEigen k (m+1) + modeEigen k m) := by
  simpa [modeEigen] using radialEigen_diff 1 1 k m

theorem modeEigen_nonneg (k m : ℕ) : 0 ≤ modeEigen k m := radialEigen_nonneg one_pos _ _ _

theorem modeEigen_increase (k m : ℕ) : (2*(m : ℝ)+1)*modeEigen k m ≤ modeEigen (k+1) m := by
  cases k with
  | zero => simp
  | succ k =>
    rw [modeEigen_step]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (modeEigen_nonneg _ _))

theorem modeEigen_lower (k m : ℕ) : (2*(m : ℝ)+1)^k ≤ modeEigen k m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (modeEigen_increase k m)

theorem modeEigen_pos (k m : ℕ) : 0 < modeEigen k m := lt_of_lt_of_le (by positivity) (modeEigen_lower k m)

end QG.Oscillator
