import QG.Recognition.JointDomains

/-! A uniform threshold for the regular columns of the power estimate. -/

noncomputable section
open scoped BigOperators

namespace QG.Spectral

/-- The threshold depends only on the column support bound, entry bound,
maximum weight change, coercivity constant and exponent. -/
theorem sparseRatioThreshold (N : ℕ) {c C L : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (exponent : ℝ) (hexponent : 0 ≤ exponent) :
    ∃ M : ℝ, ∀ {ι : Type} (T : ι → ι → ℂ) (d a : ι → ℝ),
      (∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r) →
      (∀ m n, ‖T m n‖ ≤ C * d n) → (∀ i, 1 ≤ a i) → (∀ i, a i ≤ d i) →
      (∀ m n, T m n ≠ 0 → |a m - a n| ≤ L) →
      ∀ (s : Finset ι) n, M ≤ a n →
        ∑ m ∈ s, ‖T m n‖ / d n * ((a m / a n) ^ exponent - 1) ^ 2 ≤ c / 2 := by
  classical
  let K := (N : ℝ) * C
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC
  let ε := c / (2 * (K + 1))
  have hε : 0 < ε := div_pos hc (by positivity)
  let g (t : ℝ) := (t ^ exponent - 1) ^ 2
  have hg : ContinuousAt g 1 :=
    ((Real.continuousAt_rpow_const 1 exponent (.inr hexponent)).sub continuousAt_const).pow 2
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hgOne : g 1 = 0 := by simp [g]
  let M := 1 + |L| / δ
  refine ⟨M, ?_⟩
  intro ι T d a hcol hentry ha had hshift s n hn
  have han : 0 < a n := zero_lt_one.trans_le (ha n)
  have hdn : 0 < d n := han.trans_le (had n)
  have hlarge : L < a n * δ := by
    have h := mul_le_mul_of_nonneg_right hn hδ.le
    have hM : M * δ = δ + L := by
      dsimp [M]
      rw [abs_of_nonneg hL, add_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
    rw [hM] at h
    linarith
  let r := s.filter fun m => T m n ≠ 0
  have hr : r.card ≤ N := by
    obtain ⟨v, hv, hcover⟩ := hcol n
    exact (Finset.card_le_card fun m hm => hcover m (Finset.mem_filter.mp hm).2).trans hv
  have hpoint (m : ι) (hm : m ∈ r) :
      ‖T m n‖ / d n * g (a m / a n) ≤ C * ε := by
    have hdist : dist (a m / a n) 1 < δ := by
      rw [Real.dist_eq, div_sub_one han.ne', abs_div, abs_of_pos han]
      exact (div_le_div_of_nonneg_right (hshift m n (Finset.mem_filter.mp hm).2) han.le).trans_lt
        ((div_lt_iff₀ han).mpr (by simpa only [mul_comm δ] using hlarge))
    have hs := hsmall hdist
    rw [Real.dist_eq, hgOne, sub_zero, abs_of_nonneg (sq_nonneg _)] at hs
    have hcoef := (div_le_iff₀ hdn).mpr (hentry m n)
    exact mul_le_mul hcoef hs.le (sq_nonneg _) hC
  change (∑ m ∈ s, ‖T m n‖ / d n * g (a m / a n)) ≤ c / 2
  calc
    _ = ∑ m ∈ r, ‖T m n‖ / d n * g (a m / a n) := by
      simp only [r, Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ => by
        by_cases h : T m n = 0 <;> simp [h]
    _ ≤ (r.card : ℝ) * (C * ε) := by
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul r _ _ hpoint
    _ ≤ (N : ℝ) * (C * ε) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (mul_nonneg hC hε.le)
    _ = K * ε := (mul_assoc _ _ _).symm
    _ ≤ (K + 1) * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le
    _ = c / 2 := by
      dsimp [ε]
      have hne : K + 1 ≠ 0 := (show 0 < K + 1 by positivity).ne'
      field_simp [hne]

/-- The exponent used by the double commutator at integer order p. -/
theorem sparseRegularThreshold (N : ℕ) {c C L : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ M : ℝ, ∀ {ι : Type} (T : ι → ι → ℂ) (d a : ι → ℝ),
      (∀ n, ∃ r : Finset ι, r.card ≤ N ∧ ∀ m, T m n ≠ 0 → m ∈ r) →
      (∀ m n, ‖T m n‖ ≤ C * d n) → (∀ i, 1 ≤ a i) → (∀ i, a i ≤ d i) →
      (∀ m n, T m n ≠ 0 → |a m - a n| ≤ L) →
      ∀ (s : Finset ι) n, M ≤ a n →
        ∑ m ∈ s, ‖T m n‖ / d n * ((a m / a n) ^ ((p : ℝ) - 1 / 2) - 1) ^ 2 ≤ c / 2 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  exact sparseRatioThreshold N hc hC hL _ (by linarith)

end QG.Spectral
