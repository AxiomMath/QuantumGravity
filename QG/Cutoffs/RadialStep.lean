import QG.Cutoffs.Radial
import QG.Oscillator.Recurrence

/-! Variation of a radial layer in the total number. For high
occupations the relative increment pays for a factor of the square
root of the number, independently of the number of retained layers. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {hbar η : ℝ} {n : ℕ}

theorem radialIncreasing (hh : 0 < hbar) (n j l : ℕ) :
    radialEigen hbar n j l ≤ radialEigen hbar n j (l+1) := by
  cases j with
  | zero => simp [radialEigen]
  | succ j =>
    rw [← sub_nonneg, radialEigen_diff]
    exact mul_nonneg (by positivity)
      (add_nonneg (radialEigen_nonneg hh _ _ _) (radialEigen_nonneg hh _ _ _))

private theorem radialLower (hh : 0 < hbar) (hn : 0 < n) (k l : ℕ) :
    hbar * (1 + (l : ℝ)) * radialEigen hbar n k l ≤ radialEigen hbar n (k+1) l := by
  have hl : hbar * (1 + (l : ℝ)) ≤ hbar * (2 * l + (n : ℝ)) := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (by linarith) hh.le
  cases k with
  | zero => rw [radialEigen_one, radialEigen, mul_one]; exact hl
  | succ k =>
    rw [radialEigen_recurrence]
    exact (mul_le_mul_of_nonneg_right hl (radialEigen_nonneg hh _ _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (radialEigen_nonneg hh _ _ _)))

theorem radialRelative (hh : 0 < hbar) (hn : 0 < n) (j l : ℕ) :
    (1 + (l : ℝ)) * (radialEigen hbar n j (l+1) - radialEigen hbar n j l) ≤
      j * (radialEigen hbar n j (l+1) + radialEigen hbar n j l) := by
  cases j with
  | zero => simp [radialEigen]
  | succ k =>
    have h := radialLower hh hn k (l+1)
    have h' : hbar * (1 + (l : ℝ)) * radialEigen hbar n k (l+1) ≤
        radialEigen hbar n (k+1) (l+1) := by
      apply le_trans _ h
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by push_cast; linarith) hh.le) (radialEigen_nonneg hh _ _ _)
    rw [radialEigen_diff]
    push_cast
    convert mul_le_mul_of_nonneg_left (add_le_add h' (radialLower hh hn k l))
      (show 0 ≤ (k : ℝ) + 1 by positivity) using 1
    ring

private theorem largeNumber {x y r j : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) (hr : 1 ≤ r)
    (hη : 0 < η) (hη' : η ≤ 1) (hj : 4*j ≤ η*r)
    (h : r^2 * (y-x) ≤ j * (y+x)) : r * (y-x) ≤ η*x := by
  have hr' : 4 * (r * (y-x)) ≤ η * (y+x) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hr)
    nlinarith only [h, mul_le_mul_of_nonneg_right hj (show 0 ≤ y+x by linarith)]
  have h₁ : η * (y-x) ≤ r * (y-x) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hxy)
  linarith [mul_nonneg hη.le hx]

theorem radialHigh (hh : 0 < hbar) (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1)
    (j l : ℕ) (hj : 4 * (j : ℝ) ≤ η * Real.sqrt (1 + l)) :
    Real.sqrt (1 + (l : ℝ)) * (radialEigen hbar n j (l+1) - radialEigen hbar n j l) ≤
      η * radialEigen hbar n j l := by
  have h₁ : 1 ≤ Real.sqrt (1 + (l : ℝ)) := by
    exact Real.sqrt_one.ge.trans (Real.sqrt_le_sqrt (by linarith))
  apply largeNumber (radialIncreasing hh n j l) (radialEigen_nonneg hh _ _ _)
    h₁ hη hη' hj
  rw [Real.sq_sqrt (by positivity)]
  exact radialRelative hh hn j l

end QG.Cutoffs
