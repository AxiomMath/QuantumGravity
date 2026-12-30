import QG.Scalar.BlackHoles.Records.Histories.HistoryParents

/-! Iteration of selected-history moments on the directed energy levels. -/

noncomputable section
open scoped Classical Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- Propagate a cost from each possible parent level to the given end. -/
def historyBackward (u : t.Port) (w : ℕ → Fin (s₀+1) → ℝ) (f : ℕ → ℝ) (e : ℕ) : ℝ :=
  ∑ k ∈ historyParentCounts t u e,
    w (historyParentLevel t u e k) k * f (historyParentLevel t u e k)

theorem historyBackward_sum_le (u : t.Port) (w : ℕ → Fin (s₀+1) → ℝ)
    (f : ℕ → ℝ) (hw : ∀ s ≤ s₀, ∀ k, 0 ≤ w s k) (hf : ∀ s ≤ s₀, 0 ≤ f s)
    (A : ℝ) (hA : ∀ s ≤ s₀, (∑ k, w s k) ≤ A) :
    (∑ e ∈ Finset.range (s₀+1), historyBackward t u w f e) ≤
      A * (∑ s ∈ Finset.range (s₀+1), f s) := by
  let U := Finset.range (s₀+1)
  have hchange (e : ℕ) (k : Fin (s₀+1)) :
      (if k ∈ historyParentCounts t u e then
        w (historyParentLevel t u e k) k * f (historyParentLevel t u e k) else 0) =
      ∑ s ∈ U, if s = historyParentLevel t u e k then w s k * f s else 0 := by
    by_cases h : historyParentLevel t u e k ∈ U
    · rw [ite_eq_left ((mem_historyParentCounts t u e k).mpr (by simpa [U] using h))]
      simp [Finset.sum_ite_eq', h]
    · rw [ite_eq_right (fun hk => h (by
          simpa [U] using (mem_historyParentCounts t u e k).mp hk))]
      simp [Finset.sum_ite_eq', h]
  have hsum (k : Fin (s₀+1)) (s : ℕ) (hs : s ∈ U) :
      (∑ e ∈ U, if s = historyParentLevel t u e k then w s k * f s else 0) ≤
        w s k * f s := by
    have hs₀ : s ≤ s₀ := by simpa [U] using hs
    have hmem : s - k.val * t.freq u ∈ U := by
      exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt (Finset.mem_range.mp hs))
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · split
      · rfl
      · exact mul_nonneg (hw s hs₀ k) (hf s hs₀)
    · intro e _ he
      exact ite_eq_right (fun h => he (by rw [h, historyParentLevel_sub]))
  calc
    (∑ e ∈ U, historyBackward t u w f e) =
        ∑ s ∈ U, ∑ k : Fin (s₀+1),
          ∑ e ∈ U, if s = historyParentLevel t u e k then w s k * f s else 0 := by
      have hstep (e : ℕ) : historyBackward t u w f e =
          ∑ k : Fin (s₀+1), ∑ s ∈ U,
            if s = historyParentLevel t u e k then w s k * f s else 0 := by
        simp only [← hchange, historyBackward, historyParentCounts, Finset.sum_filter,
          Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [hstep]
      rw [Finset.sum_comm (s := U)]
      conv_lhs =>
        enter [2, k]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ ≤ ∑ s ∈ U, ∑ k, w s k * f s :=
      Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun k _ => hsum k s hs
    _ ≤ A * (∑ s ∈ U, f s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hA s (by simpa [U] using hs))
        (hf s (by simpa [U] using hs))

/-- Product of the edge weights on the first m ports of a history. -/
def historyWeight (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (π : Path t) (m : ℕ) : ℝ :=
  ∏ u : t.Port, if u.val < m then w u (prior t π u.val) (π u) else 1

theorem historyWeight_succ (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (π : Path t) (u : t.Port) :
    historyWeight t w π (u.val+1) = historyWeight t w π u.val * w u (prior t π u.val) (π u) := by
  let c (j : t.Port) := w j (prior t π j.val) (π j)
  have h (j : t.Port) :
      (if j.val < u.val+1 then c j else 1) =
        (if j.val < u.val then c j else 1) * (if j = u then c u else 1) := by
    by_cases hj : j = u
    · subst j
      simp
    · have hne : j.val ≠ u.val := fun h => hj (Fin.ext h)
      simp only [ite_eq_right hj, mul_one, show j.val < u.val+1 ↔ j.val < u.val by omega]
  change (∏ j, if j.val < u.val+1 then c j else 1) = (∏ j, if j.val < u.val then c j else 1) * c u
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The diagonal part of the recursion, retaining each path's input. -/
def historyDiagonal (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (S : Finset (Path t)) (m e : ℕ)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) : ℝ :=
  ∑ π ∈ S, if prior t π m = e then historyWeight t w π m * ‖X π‖ ^ 2 else 0

theorem historyDiagonal_succ (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (S : Finset (Path t))
    (u : t.Port) {e : ℕ} (he : 0 < e)
    (X : Path t → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    historyDiagonal t w S (u.val+1) e X = ∑ k ∈ historyParentCounts t u e,
      w u (historyParentLevel t u e k) k *
        historyDiagonal t w (S.filter (fun π => π u = k)) u.val (historyParentLevel t u e k) X := by
  simp only [historyDiagonal, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hend : prior t π (u.val+1) = e
  · have hp := prior_eq_historyParentLevel t π u he hend
    have hk : π u ∈ historyParentCounts t u e :=
      (mem_historyParentCounts t u e _).mpr (hp ▸ Nat.sub_le _ _)
    rw [ite_eq_left hend, Finset.sum_eq_single_of_mem (π u) hk]
    · simp only [ite_true, ite_eq_left hp, historyWeight_succ]
      rw [← hp]
      ring
    · exact fun k _ hne => ite_eq_right hne.symm
  · rw [ite_eq_right hend]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : π u = k
    · have hp : prior t π u.val ≠ historyParentLevel t u e k := by
        intro hp
        exact hend (by rw [prior_succ, hk, hp, historyParentLevel_sub])
      simp [hk, hp]
    · simp [hk]

/-- Add a uniform cost at each layer and propagate earlier costs through
the same transition weights. -/
def historyAccumulatedError (w : t.Port → ℕ → Fin (s₀+1) → ℝ) (B : ℝ) :
    ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | m+1 => fun e => if hm : m < t.slots*t.rounds then
      B + historyBackward t ⟨m,hm⟩ (w ⟨m,hm⟩) (historyAccumulatedError w B m) e else 0

theorem historyAccumulatedError_nonneg (w : t.Port → ℕ → Fin (s₀+1) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ u s, s ≤ s₀ → ∀ k, 0 ≤ w u s k)
    (m e : ℕ) :
    0 ≤ historyAccumulatedError t w B m e := by
  induction m generalizing e with
  | zero => exact le_rfl
  | succ m ih =>
    simp only [historyAccumulatedError]
    split
    · apply add_nonneg hB
      exact Finset.sum_nonneg fun k hk => mul_nonneg
        (hw _ _ ((mem_historyParentCounts t _ _ _).mp hk) _) (ih _)
    · exact le_rfl

theorem historyAccumulatedError_sum_le (w : t.Port → ℕ → Fin (s₀+1) → ℝ) {B A : ℝ}
    (hB : 0 ≤ B) (hA : 1 ≤ A) (hw : ∀ u s, s ≤ s₀ → ∀ k, 0 ≤ w u s k)
    (hsum : ∀ u s, s ≤ s₀ → (∑ k, w u s k) ≤ A)
    (m : ℕ) :
    (∑ e ∈ Finset.range (s₀+1), historyAccumulatedError t w B m e) ≤
      (s₀+1 : ℝ) * B * m * A ^ m := by
  induction m with
  | zero => simp [historyAccumulatedError]
  | succ m ih =>
    by_cases hm : m < t.slots*t.rounds
    · simp only [historyAccumulatedError, dite_eq_left hm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have h := historyBackward_sum_le t ⟨m,hm⟩ (w ⟨m,hm⟩)
        (historyAccumulatedError t w B m) (hw _) (fun e _ =>
          historyAccumulatedError_nonneg t w hB hw m e) A (hsum _)
      refine (add_le_add_right (h.trans (mul_le_mul_of_nonneg_left ih (by linarith))) _).trans ?_
      rw [pow_succ]
      have hpow : 1 ≤ A ^ m * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hA
      have hcost := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (s₀+1 : ℝ) * B by positivity)
      nlinarith only [hcost]
    · simp only [historyAccumulatedError, dite_eq_right hm, Finset.sum_const_zero]
      positivity

end QG.Scalar.Records
