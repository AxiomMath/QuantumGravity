import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathExponential

/-! Prefix extraction for a fixed retained terminal node. -/

noncomputable section

namespace QG.Scalar.Microscopic.StrictHaarTree

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*} {start : Level}
  (T : StrictHaarTree Level Edge start)

/-- The literal prefix at visit `i` of a specified retained terminal node. -/
def ancestor : (N : ℕ) → T.Node N → (i : ℕ) → i ≤ N → T.Node i
  | 0, a, i, h => (Nat.eq_zero_of_le_zero h).symm ▸ a
  | N+1, a, i, h =>
    if he : i = N+1 then he.symm ▸ a else ancestor N (T.parent N a) i (by omega)

@[simp] theorem ancestor_self (N : ℕ) (v : T.Node N) : ancestor T N v N le_rfl = v := by
  cases N <;> simp [ancestor]

theorem ancestor_of_lt {N : ℕ} (v : T.Node (N+1)) {i : ℕ} (hi : i ≤ N) :
    ancestor T (N+1) v i (by omega) = ancestor T N (T.parent N v) i hi := by
  have hn : i ≠ N+1 := by omega
  simp [ancestor, hn]

theorem ancestor_parent (N : ℕ) (v : T.Node N) {i : ℕ} (hi : i < N) :
    T.parent i (ancestor T N v (i+1) (by omega)) = ancestor T N v i hi.le := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le (show i ≤ N from by omega) with rfl | hlt
    · rw [ancestor_self, ancestor_of_lt T v le_rfl, ancestor_self]
    · rw [ancestor_of_lt T v (Nat.succ_le_of_lt hlt), ancestor_of_lt T v hlt.le]
      exact ih _ hlt

theorem ancestor_innovationSum_le_max (inc : ∀ i, T.Node (i+1) → ℝ)
    (N : ℕ) (v : T.Node N) {i : ℕ} (hi : i ≤ N) :
    innovationSum T inc i (ancestor T N v i hi) ≤ innovationMax T inc N v := by
  induction N with
  | zero =>
    have hi₀ : i = 0 := by omega
    subst i
    exact le_rfl
  | succ N ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rw [ancestor_self, innovationMax]
      exact le_max_right _ _
    · rw [ancestor_of_lt T v (show i ≤ N by omega), innovationMax]
      exact (ih _ (by omega)).trans (le_max_left _ _)

theorem innovationSum_neg (inc : ∀ i, T.Node (i+1) → ℝ) (N : ℕ) (v : T.Node N) :
    innovationSum T (fun i a => -inc i a) N v = -innovationSum T inc N v := by
  induction N with
  | zero => simp [innovationSum]
  | succ N ih => simp only [innovationSum, ih, neg_add]

/-- The two maximal comparisons control every centered prefix of this
single terminal tree node. -/
theorem ancestor_innovationSum_abs_le (inc : ∀ i, T.Node (i+1) → ℝ) (N : ℕ) (v : T.Node N)
    {ε : ℝ} (hplus : innovationMax T inc N v ≤ ε)
    (hminus : innovationMax T (fun i a => -inc i a) N v ≤ ε) {i : ℕ} (hi : i ≤ N) :
    |innovationSum T inc i (ancestor T N v i hi)| ≤ ε := by
  have hp := (ancestor_innovationSum_le_max T inc N v hi).trans hplus
  have hm := (ancestor_innovationSum_le_max T (fun i a => -inc i a) N v hi).trans hminus
  rw [innovationSum_neg] at hm
  exact abs_le.mpr ⟨neg_le.mp hm, hp⟩

theorem not_rejected_ancestor (reject : ∀ i, T.Node (i+1) → Prop)
    (N : ℕ) (v : T.Node N) (hv : ¬ hasRejectedEdge T reject N v) {i : ℕ} (hi : i < N) :
    ¬ reject i (ancestor T N v (i+1) (by omega)) := by
  induction N with
  | zero => omega
  | succ N ih =>
    change ¬ (hasRejectedEdge T reject N (T.parent N v) ∨ reject N v) at hv
    rcases Nat.eq_or_lt_of_le (show i ≤ N by omega) with rfl | hlt
    · rw [ancestor_self]
      exact fun h => hv (Or.inr h)
    · rw [ancestor_of_lt T v (Nat.succ_le_of_lt hlt)]
      exact ih _ (fun h => hv (Or.inl h)) hlt

end QG.Scalar.Microscopic.StrictHaarTree
