import QG.Scalar.BlackHoles.Records.Histories.HistoryIteration
import QG.Scalar.BlackHoles.Records.Histories.HistoryMoment

/-! Backward iteration with a fixed suffix at every node of the recursion. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem selectedHistorySecondMoment_zero (S : Finset (Path t)) (τ : Path t)
    (hS : ∀ π ∈ S, ∀ j : t.Port, 0 ≤ j.val → π j = τ j)
    (e : ℕ) (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (w : t.Port → ℕ → Fin (s₀+1) → ℝ) :
    selectedHistorySecondMoment t S 0 e X = historyDiagonal t w S 0 e X := by
  have hsub : S ⊆ {τ} := by
    intro π hπ
    apply Finset.mem_singleton.mpr
    exact funext fun j => hS π hπ j (Nat.zero_le _)
  by_cases hτ : τ ∈ S
  · have hsingleton : S = {τ} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hτ)
    subst S
    by_cases he : s₀ = e
    · subst e
      have hp (z : Draw t) : historyPrefixAtLevel t z τ 0 (prior_zero t τ) =
          (1 : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) := by
        ext b a
        simp [historyPrefixAtLevel, prefixMatrix, pathVector_zero, Matrix.one_apply, Fin.ext_iff]
      simp only [selectedHistorySecondMoment, selectedHistoryMatrix, Finset.sum_singleton,
        selectedHistoryTerm, hp,
        Matrix.conjTranspose_one, Matrix.mul_one, historyDiagonal, prior_zero, ite_true,
        historyWeight, Nat.not_lt_zero, one_mul]
      let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
      rw [realAverage_formula, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel_left₀ _ (by positivity)]
      simp only [dite_true, ite_false, Finset.prod_const_one, one_mul]
    · simp [selectedHistorySecondMoment, selectedHistoryMatrix, selectedHistoryTerm, prior_zero,
        he, realAverage_formula, historyDiagonal]
  · have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun π hπ =>
      hτ ((Finset.mem_singleton.mp (hsub hπ)) ▸ hπ)
    simp [hEmpty, selectedHistorySecondMoment, selectedHistoryMatrix, historyDiagonal,
      realAverage_formula]

set_option maxHeartbeats 800000 in
/-- An additive bound for one step, uniform on compatible selections, propagates
with exactly the specified diagonal weights and the backward error budget. -/
theorem selectedHistorySecondMoment_iterate
    (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (B : ℝ) {floor n : ℕ} (hfloor : 0 < floor)
    (hw : ∀ u s, s ≤ s₀ → ∀ k, 0 ≤ w u s k)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hstep : ∀ (u : t.Port), u.val < n → ∀ (S : Finset (Path t)) (τ : Path t),
      (∀ π ∈ S, ∀ j : t.Port, u.val+1 ≤ j.val → π j = τ j) →
      ∀ e ≥ floor, selectedHistorySecondMoment t S (u.val+1) e X ≤
        (∑ k ∈ historyParentCounts t u e, w u (historyParentLevel t u e k) k *
          selectedHistorySecondMoment t (S.filter fun π => π u = k)
            u.val (historyParentLevel t u e k) X) + B)
    (S : Finset (Path t)) {m : ℕ} (hm : m ≤ t.slots*t.rounds) (hmn : m ≤ n)
    (τ : Path t) (hS : ∀ π ∈ S, ∀ j : t.Port, m ≤ j.val → π j = τ j)
    {e : ℕ} (he : floor ≤ e) :
    selectedHistorySecondMoment t S m e X ≤
      historyDiagonal t w S m e X + historyAccumulatedError t w B m e := by
  induction m generalizing S τ e with
  | zero =>
    rw [selectedHistorySecondMoment_zero t S τ hS e X w, historyAccumulatedError, add_zero]
  | succ m ih =>
    let u : t.Port := ⟨m, hm⟩
    have hbound k (hk : k ∈ historyParentCounts t u e) :
        selectedHistorySecondMoment t (S.filter fun π => π u = k) u.val
          (historyParentLevel t u e k) X ≤
        historyDiagonal t w (S.filter fun π => π u = k) u.val (historyParentLevel t u e k) X +
          historyAccumulatedError t w B u.val (historyParentLevel t u e k) := by
      apply ih (S.filter fun π => π u = k) (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hmn)
        (Function.update τ u k)
      · intro π hπ j hj
        have hp := Finset.mem_filter.mp hπ
        by_cases hju : j = u
        · subst j
          simpa using hp.2
        · rw [Function.update_of_ne hju]
          exact hS π hp.1 j (by
            have hne : j.val ≠ u.val := fun h => hju (Fin.ext h)
            exact Nat.succ_le_of_lt (lt_of_le_of_ne hj (Ne.symm hne)))
      · exact he.trans (Nat.le_add_right _ _)
    refine (hstep u hmn S τ hS e he).trans ?_
    rw [historyDiagonal_succ t w S u (hfloor.trans_le he) X,
      historyAccumulatedError]
    simp only [dite_eq_left (show m < t.slots*t.rounds from hm), historyBackward]
    have hsum := Finset.sum_le_sum
      (fun k hk => mul_le_mul_of_nonneg_left (hbound k hk)
        (hw u _ ((mem_historyParentCounts t u e k).mp hk) k))
    simp only [mul_add, Finset.sum_add_distrib] at hsum
    linarith only [hsum]

end QG.Scalar.Records
