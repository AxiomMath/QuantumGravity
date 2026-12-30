import QG.ScalarModel.BlackHoles.SharpGuard

open QG.ScalarModel QG.ScalarModel.BH
open scoped BigOperators

namespace QG.Canonical.BH

private theorem one_le_countScale (c : Constants) {n : ℕ} (k : Shell n) :
    1 ≤ (1 + Guard.A c k) ^ 6 := by
  have hRounded : 0 ≤ Guard.A c k := by
    unfold Guard.A sumEnergy
    refine Finset.sum_nonneg fun j _ => ?_
    unfold rounded
    split
    · positivity
    · unfold frequency Constants.length
      positivity
  exact one_le_pow₀ (le_add_of_nonneg_right hRounded)

theorem numberRow_low (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n)
    (h : (n : ℝ) ≤ (1 + Guard.A c k) ^ 6) :
    Guard.numberRow c b k 0 = 1 ∧ ∀ j, Guard.numberRow c b k (j + 1) = 0 := by
  have hStep : step b.number 1 2 := b.support.2.2.2.2.2
  have hRatio : (n : ℝ) / (1 + Guard.A c k) ^ 6 ≤ 1 :=
    (div_le_iff₀ (zero_lt_one.trans_le (one_le_countScale c k))).mpr (by simpa using h)
  have hAngle : Guard.angle c b k = 0 := by
    rw [Guard.angle, hStep.2.2.2.1 _ hRatio, mul_zero, zero_div]
  simp [Guard.numberRow, hAngle]

theorem numberRow_high (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n)
    (h : 2 * (1 + Guard.A c k) ^ 6 ≤ (n : ℝ)) :
    Guard.numberRow c b k 0 = 0 ∧ ∀ j, Guard.numberRow c b k (j + 1) = b.counts j n := by
  have hStep : step b.number 1 2 := b.support.2.2.2.2.2
  have hRatio : 2 ≤ (n : ℝ) / (1 + Guard.A c k) ^ 6 :=
    (le_div_iff₀ (zero_lt_one.trans_le (one_le_countScale c k))).mpr h
  have hAngle : Guard.angle c b k = Real.pi / 2 := by
    rw [Guard.angle, hStep.2.2.2.2 _ hRatio, mul_one]
  simp [Guard.numberRow, hAngle]

theorem numberRow_square (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n) :
    HasSum (fun j => Guard.numberRow c b k j ^ 2) 1 := by
  by_cases hTwo : 2 ≤ n
  · have hTail : HasSum (fun j => Guard.numberRow c b k (j + 1) ^ 2)
        (Real.sin (Guard.angle c b k) ^ 2) := by
      simpa only [Guard.numberRow, mul_pow, mul_one] using
        (b.dyadic.2 n (by exact_mod_cast hTwo)).mul_left (Real.sin (Guard.angle c b k) ^ 2)
    simpa only [Finset.sum_range_one, Guard.numberRow, Real.sin_sq_add_cos_sq] using
      (hasSum_nat_add_iff (f := fun j => Guard.numberRow c b k j ^ 2) 1).mp hTail
  · have hSmall : (n : ℝ) ≤ 1 := by
      exact_mod_cast (show n ≤ 1 by omega)
    have hLow := numberRow_low c b k (hSmall.trans (one_le_countScale c k))
    have hTail : HasSum (fun j => Guard.numberRow c b k (j + 1) ^ 2) 0 := by
      apply hasSum_zero.congr_fun
      intro j
      simp [hLow.2 j]
    simpa only [Finset.sum_range_one, hLow.1, one_pow, zero_add] using
      (hasSum_nat_add_iff (f := fun j => Guard.numberRow c b k j ^ 2) 1).mp hTail

theorem first_vanish (c : Constants) (b : Guard.Steps) {n : ℕ} (k : Shell n)
    (h : ¬Guard.inCount c k) : Guard.numberRow c b k 0 = 0 := by
  change ¬((n : ℝ) ≤ 2 * (1 + Guard.A c k) ^ 6) at h
  exact (numberRow_high c b k (le_of_lt (lt_of_not_ge h))).1

end QG.Canonical.BH
