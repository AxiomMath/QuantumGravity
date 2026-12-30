import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Exponential

/-! A polynomial step with exponentially small binomial tails. -/

noncomputable section

open Finset Polynomial

namespace QG.Scalar.Measurements.Area.LowBlock

def majorityPolynomial (k : ℕ) : ℝ[X] :=
  ∑ j ∈ (range (2*k+1)).filter (fun j => k ≤ j),
    C ((2*k).choose j : ℝ) * X^j * (1-X)^(2*k-j)

theorem majorityPolynomial_degree (k : ℕ) : (majorityPolynomial k).natDegree ≤ 2*k := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' : j ≤ 2*k := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
  have hone : (1-X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  calc
    _ ≤ (C ((2*k).choose j : ℝ) * X^j).natDegree + ((1-X : ℝ[X])^(2*k-j)).natDegree :=
      natDegree_mul_le
    _ ≤ j+(2*k-j) := Nat.add_le_add
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
      ((natDegree_pow_le_of_le _ hone).trans_eq (Nat.mul_one _))
    _ = _ := Nat.add_sub_of_le hj'

private def binomialTerm (k : ℕ) (t : ℝ) (j : ℕ) :=
  ((2*k).choose j : ℝ) * (t^j * (1-t)^(2*k-j))

private theorem binomial_sum (k : ℕ) (t : ℝ) :
    ∑ j ∈ range (2*k+1), binomialTerm k t j = 1 := by
  have h := add_pow t (1-t) (2*k)
  rw [add_sub_cancel, one_pow] at h
  refine (sum_congr rfl fun j _ => ?_).trans h.symm
  unfold binomialTerm
  ring

private theorem majority_eval (k : ℕ) (t : ℝ) :
    (majorityPolynomial k).eval t =
      ∑ j ∈ (range (2*k+1)).filter (fun j => k ≤ j), binomialTerm k t j := by
  simp only [majorityPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, eval_sub, eval_one, binomialTerm, mul_assoc]

private theorem majority_eval_complement (k : ℕ) (t : ℝ) :
    1-(majorityPolynomial k).eval t =
      ∑ j ∈ (range (2*k+1)).filter (fun j => ¬ k ≤ j), binomialTerm k t j := by
  rw [majority_eval, ← binomial_sum k t,
    ← sum_filter_add_sum_filter_not (range (2*k+1)) (fun j => k ≤ j), add_sub_cancel_left]

theorem majorityPolynomial_bounds (k : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ (majorityPolynomial k).eval t ∧ (majorityPolynomial k).eval t ≤ 1 := by
  have hn (j : ℕ) : 0 ≤ binomialTerm k t j := by dsimp [binomialTerm]; positivity
  refine ⟨?_, sub_nonneg.mp ?_⟩
  · rw [majority_eval]
    exact sum_nonneg fun j _ => hn j
  · rw [majority_eval_complement]
    exact sum_nonneg fun j _ => hn j

private theorem binomial_split {k j : ℕ} (hj : k ≤ j) (hj' : j ≤ 2*k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : a^j * b^(2*k-j) ≤ (a*b)^k := by
  have hdecomp : j-k+(2*k-j) = k := by omega
  have hb := ha.trans hab
  calc
    _ = a^k * (a^(j-k)*b^(2*k-j)) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
    _ ≤ a^k * (b^(j-k)*b^(2*k-j)) := by gcongr
    _ = _ := by rw [← pow_add, hdecomp, mul_pow]

private theorem binomial_tail {k : ℕ} {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (s : Finset ℕ) (hs : s ⊆ range (2*k+1))
    (h : ∀ j ∈ s, t^j * (1-t)^(2*k-j) ≤ (t*(1-t))^k) :
    ∑ j ∈ s, binomialTerm k t j ≤ Real.exp (-(k : ℝ)*(2*t-1)^2) := by
  have hmass : (∑ j ∈ s, ((2*k).choose j : ℝ)) ≤ 2^(2*k) := by
    calc
      _ ≤ ∑ j ∈ range (2*k+1), ((2*k).choose j : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ = _ := by exact_mod_cast Nat.sum_range_choose (2*k)
  calc
    _ ≤ ∑ j ∈ s, ((2*k).choose j : ℝ) * (t*(1-t))^k :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (by positivity)
    _ ≤ 2^(2*k)*(t*(1-t))^k := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = (1-(2*t-1)^2)^k := by rw [pow_mul, ← mul_pow]; congr 1; ring
    _ ≤ Real.exp (-(k : ℝ)*(2*t-1)^2) := by
      rw [show -(k : ℝ)*(2*t-1)^2 = (k : ℝ)*(-(2*t-1)^2) by ring, Real.exp_nat_mul]
      refine pow_le_pow_left₀ ?_ (Real.one_sub_le_exp_neg _) _
      nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]

theorem majorityPolynomial_low (k : ℕ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1/2) :
    (majorityPolynomial k).eval t ≤ Real.exp (-(k : ℝ)*(2*t-1)^2) := by
  rw [majority_eval]
  refine binomial_tail ht₀ (by linarith) _ (filter_subset _ _) (fun j hj => ?_)
  rcases mem_filter.mp hj with ⟨hj', hj⟩
  exact binomial_split hj (Nat.le_of_lt_succ (mem_range.mp hj')) ht₀ (by linarith)

theorem majorityPolynomial_high (k : ℕ) {t : ℝ} (ht₀ : 1/2 ≤ t) (ht₁ : t ≤ 1) :
    1-(majorityPolynomial k).eval t ≤ Real.exp (-(k : ℝ)*(2*t-1)^2) := by
  rw [majority_eval_complement]
  refine binomial_tail (by linarith) ht₁ _ (filter_subset _ _) (fun j hj => ?_)
  have hj' : j < k := Nat.lt_of_not_ge (mem_filter.mp hj).2
  have hh := binomial_split (k := k) (j := 2*k-j) (by omega) (by omega)
    (sub_nonneg.mpr ht₁) (show 1-t ≤ t by linarith)
  have hdiff : 2*k-(2*k-j) = j := by omega
  rw [hdiff, mul_comm ((1-t)^(2*k-j)), mul_comm (1-t) t] at hh
  exact hh

end QG.Scalar.Measurements.Area.LowBlock
