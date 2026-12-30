import QG.Scalar.Integration.SlowRows.RegisteredSlowDegrees

/-! The diagonal binomial correction in the slow creation row. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel.BH (r)

set_option autoImplicit false

/-- Average the finite binomial correction over dyadic cells of the total count
`m`, with `n` the occupation of the local space spanned by the modes. -/
def slowCorrection (k m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*k+1), slowBinomial (slowDegree k i) n * slowXi k i m

theorem slowCorrection_zero (k m : ℕ) : slowCorrection k m 0 = 1 := by
  simpa only [slowCorrection, slowBinomial_zero, one_mul] using slowXi_sum k m

theorem slowCorrection_eq_zero_of_lt {k m n : ℕ} (h : k / 512 < n) :
    slowCorrection k m n = 0 := by
  unfold slowCorrection
  exact Finset.sum_eq_zero fun i _ => by
    rw [slowBinomial_eq_zero_of_lt ((slowDegree_le k i).trans_lt h), zero_mul]

theorem slowCorrection_abs_le (k m n : ℕ) :
    |slowCorrection k m n| ≤ (r k) ^ (1/512 : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (2*k+1), |slowBinomial (slowDegree k i) n * slowXi k i m| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (2*k+1), (r k) ^ (1/512 : ℝ) * slowXi k i m := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (slowXi_nonneg k i m)]
      exact mul_le_mul_of_nonneg_right
        (slowBinomial_cell_abs_le k i n)
        (slowXi_nonneg k i m)
    _ = _ := by rw [← Finset.mul_sum, slowXi_sum, mul_one]

/-- The creation multiplier is the positive-count indicator minus a
correction confined to the positive occupations through the degree ceiling. -/
theorem slowCorrection_multiplier (k m n : ℕ) :
    1 - slowCorrection k m n = (if 0 < n then (1 : ℝ) else 0) -
      (if 0 < n ∧ n ≤ k / 512 then slowCorrection k m n else 0) := by
  by_cases hn : 0 < n
  · by_cases hCut : n ≤ k / 512
    · simp only [hn, hCut, and_self, ite_true]
    · simp only [hn, hCut, and_false, ite_true, ite_false,
        slowCorrection_eq_zero_of_lt (lt_of_not_ge hCut)]
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp only [lt_irrefl, ite_false, false_and, slowCorrection_zero, sub_self]

/-- The literal multiplier on the input of the three creation operators. -/
def slowMultiplier (k M n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2*k+1), (1 - slowBinomial (slowDegree k i) n) * slowXi k i M

theorem slowMultiplier_eq_sub_correction (k M n : ℕ) :
    slowMultiplier k M n = 1 - slowCorrection k M n := by
  simp only [slowMultiplier, sub_mul, one_mul, Finset.sum_sub_distrib, slowXi_sum,
    slowCorrection]

theorem slowMultiplier_zero (k M : ℕ) : slowMultiplier k M 0 = 0 := by
  rw [slowMultiplier_eq_sub_correction, slowCorrection_zero, sub_self]

theorem slowMultiplier_eq_one_of_lt {k M n : ℕ} (h : k / 512 < n) :
    slowMultiplier k M n = 1 := by
  rw [slowMultiplier_eq_sub_correction, slowCorrection_eq_zero_of_lt h, sub_zero]

theorem slowMultiplier_abs_le (k M n : ℕ) :
    |slowMultiplier k M n| ≤ 1 + (r k) ^ (1/512 : ℝ) := by
  rw [slowMultiplier_eq_sub_correction]
  calc
    _ ≤ |(1 : ℝ)| + |slowCorrection k M n| := abs_sub _ _
    _ = 1 + |slowCorrection k M n| := by rw [abs_one]
    _ ≤ _ := add_le_add_right (slowCorrection_abs_le k M n) 1

end QG.Scalar.Integration.RegisteredSplitting
