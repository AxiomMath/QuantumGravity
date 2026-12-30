import QG.Recognition.JointDomains
import Mathlib.Algebra.Order.Chebyshev

/-! Uniform upper bounds for the finite restrictions of a sparse matrix. -/

noncomputable section
open scoped BigOperators

namespace QG.Spectral

variable {ι : Type}

private theorem card_filter_support_le {f : ι → ℂ} {N : ℕ}
    (h : ∃ r : Finset ι, r.card ≤ N ∧ ∀ i, f i ≠ 0 → i ∈ r) (s : Finset ι)
    [DecidablePred fun i => f i ≠ 0] : (s.filter fun i => f i ≠ 0).card ≤ N := by
  obtain ⟨r, hr, hs⟩ := h
  exact (Finset.card_le_card fun i hi => hs i (Finset.mem_filter.mp hi).2).trans hr

/-- Row and column support bounds give a finite weighted graph estimate. -/
theorem finiteSparseUpper (T : ι → ι → ℂ) (N : ℕ)
    (hcol : ∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r)
    (hrow : ∀ m, ∃ r : Finset ι, r.card ≤ N ∧ ∀ n, T m n ≠ 0 → n ∈ r)
    (a b : ι → ℝ) (K : ℝ)
    (hentry : ∀ m n, T m n ≠ 0 → |a m| * ‖T m n‖ ≤ K * |b n|)
    (s t : Finset ι) (u : ι → ℂ) :
    (∑ i ∈ t, ‖(a i : ℂ) * ∑ j ∈ s, T i j * u j‖ ^ 2) ≤
      ((N : ℝ) * K) ^ 2 * ∑ i ∈ s, ‖(b i : ℂ) * u i‖ ^ 2 := by
  classical
  let r (i : ι) := s.filter fun j => T i j ≠ 0
  let q (j : ι) := t.filter fun i => T i j ≠ 0
  let z (i j : ι) := (a i : ℂ) * (T i j * u j)
  let W (j : ι) := ‖(b j : ℂ) * u j‖
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hr (i : ι) : (r i).card ≤ N := card_filter_support_le (hrow i) s
  have hq (j : ι) : (q j).card ≤ N := card_filter_support_le (hcol j) t
  have hz (i j : ι) (h : T i j ≠ 0) : ‖z i j‖ ≤ K * W j := by
    simp only [z, W, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hentry i j h) (norm_nonneg _)
  have hrewrite (i : ι) : (a i : ℂ) * (∑ j ∈ s, T i j * u j) = ∑ j ∈ r i, z i j := by
    simp only [r, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : T i j = 0 <;> simp [z, h]
  have hrowBound (i : ι) : ‖(a i : ℂ) * ∑ j ∈ s, T i j * u j‖ ^ 2 ≤
      ((N : ℝ) * K ^ 2) * ∑ j ∈ r i, W j ^ 2 := by
    rw [hrewrite i]
    calc
      _ ≤ (∑ j ∈ r i, ‖z i j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((r i).card : ℝ) * ∑ j ∈ r i, ‖z i j‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (N : ℝ) * ∑ j ∈ r i, (K * W j) ^ 2 := by
        apply mul_le_mul (by exact_mod_cast hr i) _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hN
        exact Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _)
          (hz i j (Finset.mem_filter.mp hj).2) 2
      _ = _ := by simp only [mul_pow, ← Finset.mul_sum]; ring
  have hswap : ∑ i ∈ t, ∑ j ∈ r i, W j ^ 2 = ∑ j ∈ s, ∑ i ∈ q j, W j ^ 2 := by
    simp only [r, q, Finset.sum_filter]
    exact Finset.sum_comm
  have hcolBound : ∑ i ∈ t, ∑ j ∈ r i, W j ^ 2 ≤ (N : ℝ) * ∑ j ∈ s, W j ^ 2 := by
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq j) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ t, ((N : ℝ) * K ^ 2) * ∑ j ∈ r i, W j ^ 2 :=
      Finset.sum_le_sum fun i _ => hrowBound i
    _ = ((N : ℝ) * K ^ 2) * ∑ i ∈ t, ∑ j ∈ r i, W j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℝ) * K ^ 2) * ((N : ℝ) * ∑ j ∈ s, W j ^ 2) :=
      mul_le_mul_of_nonneg_left hcolBound (mul_nonneg hN (sq_nonneg _))
    _ = _ := by dsimp [W]; ring

/-- A uniform bound, divided by two, for the exceptional columns of the power estimate. -/
def sparseExceptionalConstant (N : ℕ) (C L M : ℝ) (p : ℕ) : ℝ :=
  (N : ℝ) * (C * max 1 M *
    (((L * max 1 M) ^ ((p : ℝ) - 1 / 2)) + (max 1 M) ^ ((p : ℝ) - 1 / 2)) ^ 2) / 2

theorem sparseExceptionalConstant_nonneg (N : ℕ) {C L M : ℝ} (hC : 0 ≤ C) (p : ℕ) :
    0 ≤ sparseExceptionalConstant N C L M p := by
  unfold sparseExceptionalConstant
  have hM : 0 ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  positivity

/-- A bound on the weights on the exceptional set gives a uniform column bound
for every finite row restriction. -/
theorem finiteSparseExceptional (T : ι → ι → ℂ) (N : ℕ)
    (hcol : ∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r)
    (d b : ι → ℝ) (hb : ∀ i, 1 ≤ b i) (hbd : ∀ i, b i ≤ d i) {C L M : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hentry : ∀ m n, ‖T m n‖ ≤ C * d n)
    (hratio : ∀ m n, T m n ≠ 0 → d m ≤ L * d n)
    (p : ℕ) (hp : 1 ≤ p) (s E : Finset ι) (hlow : ∀ i ∈ E, d i ≤ M) (n : ι) (hn : n ∈ E) :
    (∑ m ∈ s, ‖T m n‖ * (b m ^ ((p : ℝ) - 1 / 2) - b n ^ ((p : ℝ) - 1 / 2)) ^ 2) ≤
      2 * sparseExceptionalConstant N C L M p := by
  classical
  let a : ℝ := (p : ℝ) - 1 / 2
  let M' := max 1 M
  let D := C * M' * (((L * M') ^ a) + M' ^ a) ^ 2
  let r := s.filter fun m => T m n ≠ 0
  have hM' : 0 ≤ M' := zero_le_one.trans (le_max_left _ _)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC hM') (sq_nonneg _)
  have hb0 (i : ι) : 0 ≤ b i := zero_le_one.trans (hb i)
  have ha : 0 ≤ a := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    dsimp [a]
    linarith
  have hnM' : d n ≤ M' := (hlow n hn).trans (le_max_right _ _)
  have hpoint (m : ι) (hm : m ∈ r) : ‖T m n‖ * (b m ^ a - b n ^ a) ^ 2 ≤ D := by
    have hmM' := (hratio m n (Finset.mem_filter.mp hm).2).trans
      (mul_le_mul_of_nonneg_left hnM' hL)
    have hdiff : |b m ^ a - b n ^ a| ≤ (L * M') ^ a + M' ^ a := by
      calc
        _ ≤ b m ^ a + b n ^ a := by
          simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg (Real.rpow_nonneg (hb0 m) _),
            abs_of_nonneg (Real.rpow_nonneg (hb0 n) _)] using abs_add_le (b m ^ a) (-(b n ^ a))
        _ ≤ _ := add_le_add (Real.rpow_le_rpow (hb0 m) ((hbd m).trans hmM') ha)
          (Real.rpow_le_rpow (hb0 n) ((hbd n).trans hnM') ha)
    have hsq : (b m ^ a - b n ^ a) ^ 2 ≤ ((L * M') ^ a + M' ^ a) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    exact mul_le_mul ((hentry m n).trans (mul_le_mul_of_nonneg_left hnM' hC)) hsq
      (sq_nonneg _) (mul_nonneg hC hM')
  change (∑ m ∈ s, ‖T m n‖ * (b m ^ a - b n ^ a) ^ 2) ≤ _
  calc
    _ = ∑ m ∈ r, ‖T m n‖ * (b m ^ a - b n ^ a) ^ 2 := by
      simp only [r, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ => by
        by_cases h : T m n = 0 <;> simp [h]
    _ ≤ ((r.card : ℕ) : ℝ) * D := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul r _ D hpoint
    _ ≤ (N : ℝ) * D := by
      have hcard : r.card ≤ N := card_filter_support_le (hcol n) s
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hD
    _ = _ := by simp only [D, a, M', sparseExceptionalConstant]; ring

end QG.Spectral
