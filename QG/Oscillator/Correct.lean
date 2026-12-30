import QG.Oscillator.SequenceDensity
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact finite-coordinate interpolation with the same uniform bounds as sequence density. -/

noncomputable section

open Set

namespace QG.Oscillator

private theorem abs_add_sum_mul_le {ι : Type*} [Fintype ι]
    {x δ : ℝ} {d y B : ι → ℝ} (hx : |x| ≤ δ)
    (hd : ∀ i, |d i| ≤ δ) (hy : ∀ i, |y i| ≤ B i) :
    |x + ∑ i, d i * y i| ≤ δ * (1 + ∑ i, B i) := by
  calc
    _ ≤ |x| + |∑ i, d i * y i| := abs_add_le _ _
    _ ≤ |x| + ∑ i, |d i * y i| :=
      add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ δ + ∑ i, δ * B i := by
      refine add_le_add hx (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hd i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans hx)
    _ = _ := by rw [← Finset.mul_sum, mul_add, mul_one]

/-- The uniform approximation by summable columns can be made exact on a prescribed finite
initial interval while retaining the same bounds on the coefficients and on the error. -/
theorem dense_sequence_columns_exact (A : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k)
    (ha : ∀ k, Summable (A k))
    (hu : ∀ (u : ℕ → ℝ), (∃ C : ℝ, ∀ n, |u n| ≤ C) →
      (∃ D : ℝ, ∀ k, |∑' n, u n * A k n| ≤ D * s k) → ∀ n, u n = 0)
    (g : ℕ → ℝ) (hg : Summable g) (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℕ →₀ ℝ, (∀ k, |c k| * s k ≤ ε) ∧
      (∀ n, |(∑ k ∈ c.support, c k * A k n) - g n| ≤ ε) ∧
      ∀ n ≤ r, (∑ k ∈ c.support, c k * A k n) = g n := by
  classical
  let V := Finsupp.linearCombination ℝ A
  let P := (LinearMap.funLeft ℝ ℝ (fun i : Fin (r + 1) => (i : ℕ))).comp V
  have hV (c : ℕ →₀ ℝ) (n : ℕ) : V c n = ∑ k ∈ c.support, c k * A k n := by
    change Finsupp.linearCombination ℝ A c n = _
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hP (c : ℕ →₀ ℝ) (i : Fin (r + 1)) : P c i = V c i := rfl
  have hbasis (i : Fin (r + 1)) : ∃ w, P w = Pi.single i 1 := by
    have hclosed : IsClosed (P.range : Set (Fin (r + 1) → ℝ)) :=
      P.range.closed_of_finiteDimensional
    suffices h : Pi.single i 1 ∈ (P.range : Set (Fin (r + 1) → ℝ)) from h
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro t ht
    let d (n : ℕ) : ℝ := if n = (i : ℕ) then 1 else 0
    have hd : Summable d := (hasSum_ite_eq (i : ℕ) (1 : ℝ)).summable
    obtain ⟨w, _, hw⟩ := dense_sequence_columns A s hs ha hu d hd (half_pos ht)
    refine ⟨P w, ⟨w, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine ((pi_norm_le_iff_of_nonneg (half_pos ht).le).mpr fun j => ?_).trans_lt (half_lt_self ht)
    have hdj : d j = (Pi.single i 1 : Fin (r + 1) → ℝ) j := by simp [d, Pi.single_apply, Fin.val_inj]
    rw [Pi.sub_apply, Real.norm_eq_abs, hP, ← hdj, hV]
    exact hw j
  choose w hw using hbasis
  let mass (k : ℕ) := s k + ∑' n, |A k n|
  let bound (v : ℕ →₀ ℝ) := ∑ k ∈ v.support, |v k| * mass k
  have hmass (k : ℕ) : 0 ≤ mass k :=
    add_nonneg (hs k).le (tsum_nonneg fun n => abs_nonneg (A k n))
  have hbound (v : ℕ →₀ ℝ) : 0 ≤ bound v :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hmass k)
  have hcoeff (v : ℕ →₀ ℝ) (k : ℕ) : |v k * s k| ≤ bound v := by
    rw [abs_mul, abs_of_pos (hs k)]
    by_cases hk : k ∈ v.support
    · calc
        _ ≤ |v k| * mass k := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (tsum_nonneg fun n => abs_nonneg (A k n))) (abs_nonneg _)
        _ ≤ bound v := Finset.single_le_sum (fun j _ => mul_nonneg (abs_nonneg _) (hmass j)) hk
    · simpa only [Finsupp.notMem_support_iff.mp hk, abs_zero, zero_mul] using hbound v
  have hval (v : ℕ →₀ ℝ) (n : ℕ) : |V v n| ≤ bound v := by
    rw [hV]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left
      (((ha k).abs.le_tsum n fun j _ => abs_nonneg (A k j)).trans ?_) (abs_nonneg _)
    exact le_add_of_nonneg_left (hs k).le
  let K : ℝ := 1 + ∑ i, bound (w i)
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => hbound (w i))
  let δ := ε / K
  have hδ : 0 < δ := div_pos he hK
  have hε : δ * K = ε := div_mul_cancel₀ ε hK.ne'
  obtain ⟨c₀, hc₀coef, hc₀val⟩ := dense_sequence_columns A s hs ha hu g hg hδ
  let d (i : Fin (r + 1)) : ℝ := g i - V c₀ i
  have hd (i : Fin (r + 1)) : |d i| ≤ δ := by
    simpa only [d, abs_sub_comm, hV] using hc₀val (i : ℕ)
  let c := c₀ + ∑ i, d i • w i
  have hcEval (k : ℕ) : c k = c₀ k + ∑ i, d i * w i k := by
    simp only [c, Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcVal (n : ℕ) : V c n = V c₀ n + ∑ i, d i * V (w i) n := by
    simp only [c, map_add, map_sum, LinearMap.map_smul, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k
    have hbase : |c₀ k * s k| ≤ δ := by
      simpa only [abs_mul, abs_of_pos (hs k)] using hc₀coef k
    have h := abs_add_sum_mul_le hbase hd (fun i => hcoeff (w i) k)
    rw [← abs_of_pos (hs k), ← abs_mul, hcEval, add_mul, Finset.sum_mul]
    simp_rw [mul_assoc]
    exact h.trans_eq hε
  · intro n
    rw [← hV, hcVal, add_sub_right_comm]
    have hbase : |V c₀ n - g n| ≤ δ := by simpa only [hV] using hc₀val n
    exact (abs_add_sum_mul_le hbase hd (fun i => hval (w i) n)).trans_eq hε
  · intro n hn
    let j : Fin (r + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    rw [← hV]
    change P c j = g n
    have hcorr : P c j = P c₀ j + ∑ i, d i * (Pi.single i 1 : Fin (r + 1) → ℝ) j := by
      simp only [c, map_add, map_sum, LinearMap.map_smul, hw, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hcorr]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, d, hP]
    change V c₀ n + (g n - V c₀ n) = g n
    ring

end QG.Oscillator
