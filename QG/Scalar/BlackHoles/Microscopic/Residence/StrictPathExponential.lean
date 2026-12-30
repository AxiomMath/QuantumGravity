import QG.Scalar.BlackHoles.Microscopic.Residence.StrictFirstHitPotential

/-! Exponential maximal comparison on the literal retained prefix tree.
The exponential score stops at its first crossing. Missing probability
at a retained row is naturally carried by the substochastic instrument. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic.StrictHaarTree

open private sum_children numerical_child from QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy
open private numerical_nonneg from QG.Scalar.BlackHoles.Microscopic.Residence.StrictFirstHitPotential

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*} {start : Level}
  (T : StrictHaarTree Level Edge start) {dimension : Level → ℕ}
  (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

/-- Innovation total on the retained path ending at the specified node. -/
def innovationSum (inc : ∀ i, T.Node (i + 1) → ℝ) : ∀ i, T.Node i → ℝ
  | 0, _ => 0
  | i + 1, b => innovationSum inc i (T.parent i b) + inc i b

/-- The maximum over the root and all visits of the same retained path. -/
def innovationMax (inc : ∀ i, T.Node (i + 1) → ℝ) : ∀ i, T.Node i → ℝ
  | 0, _ => 0
  | i + 1, b => max (innovationMax inc i (T.parent i b)) (innovationSum T inc (i+1) b)

private theorem numerical_weighted_le (hfit : T.Substochastic A) (N : ℕ)
    (W : ∀ i, T.Node i → ℝ) {C : ℝ} (hC : 0 ≤ C) (hroot : ∀ a, W 0 a ≤ C)
    (hrow : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) b.val) ≤ W i a) :
    (∑ b : T.Node N, T.numerical A hfit N b * W N b) ≤ C := by
  have h (i : ℕ) (hi : i ≤ N) : (∑ b : T.Node i, T.numerical A hfit i b * W i b) ≤ C := by
    induction i with
    | zero =>
      calc
        _ ≤ ∑ _ : T.Node 0, C := Finset.sum_le_sum fun b _ => by
          rw [numerical, one_mul]
          exact hroot b
        _ ≤ C := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_of_le_one_left hC (Nat.cast_le_one.mpr
            (Fintype.card_le_one_iff_subsingleton.mpr T.root_unique))
    | succ i ih =>
      refine le_trans ?_ (ih (by omega))
      rw [← sum_children T i]
      apply Finset.sum_le_sum
      intro a _
      simp_rw [numerical_child T A hfit, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i (by omega) a) (numerical_nonneg T A hfit i a)
  exact h N le_rfl

/-- The retained rows pay a conditional exponential bound up to visit `N`.
It controls the numerical mass of all retained paths which cross at any
visit, with one terminal exponential budget and no union over visits. -/
theorem numerical_innovationMax_le (hfit : T.Substochastic A) (N : ℕ)
    (inc : ∀ i, T.Node (i+1) → ℝ) {θ κ ε : ℝ} (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hmgf : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * Real.exp (θ * inc i b.val)) ≤ Real.exp κ) :
    (∑ b : T.Node N, if ε ≤ innovationMax T inc N b then T.numerical A hfit N b else 0) ≤
      Real.exp ((N : ℝ) * κ - θ * ε) := by
  let target := Real.exp ((N : ℝ) * κ - θ * ε)
  let W : ∀ i, T.Node i → ℝ := fun i a =>
    if ε ≤ innovationMax T inc i a then 1 else
      Real.exp (((N : ℝ) - i) * κ + θ * (innovationSum T inc i a - ε))
  have hroot (a : T.Node 0) : W 0 a = target := by
    simp [W, target, innovationMax, innovationSum, not_le.mpr hε, sub_eq_add_neg, mul_neg]
  have hrow (i : ℕ) (hi : i < N) (a : T.Node i) :
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) b.val) ≤ W i a := by
    by_cases hit : ε ≤ innovationMax T inc i a
    · have hchild (b : T.Child i a) : ε ≤ innovationMax T inc (i+1) b.val := by
        simp only [innovationMax, b.property]
        exact hit.trans (le_max_left _ _)
      simp only [W, ite_eq_left hit, ite_eq_left (hchild _), mul_one]
      exact (T.row A hfit i a).probability_sum_le_one
    · let C := Real.exp (((N : ℝ) - (i + 1 : ℕ)) * κ + θ * (innovationSum T inc i a - ε))
      have hchild (b : T.Child i a) : W (i+1) b.val ≤ C * Real.exp (θ * inc i b.val) := by
        have heq : C * Real.exp (θ * inc i b.val) =
            Real.exp (((N : ℝ) - (i+1 : ℕ)) * κ + θ * (innovationSum T inc (i+1) b.val - ε)) := by
          rw [← Real.exp_add]
          simp only [innovationSum, b.property]
          congr 1
          ring
        rw [heq]
        by_cases hh : ε ≤ innovationMax T inc (i+1) b.val
        · have hs : ε ≤ innovationSum T inc (i+1) b.val := by
            simpa only [innovationMax, b.property, le_max_iff, hit, false_or] using hh
          dsimp only [W]
          rw [ite_eq_left hh]
          exact Real.one_le_exp (add_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hκ)
            (mul_nonneg hθ (sub_nonneg.mpr hs)))
        · simp only [W, ite_eq_right hh, le_refl]
      calc
        _ ≤ ∑ b : T.Child i a, (T.row A hfit i a).probability b * (C * Real.exp (θ * inc i b.val)) :=
          Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hchild b)
            ((T.row A hfit i a).probability_nonneg b))
        _ = C * ∑ b : T.Child i a, (T.row A hfit i a).probability b * Real.exp (θ * inc i b.val) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        _ ≤ C * Real.exp κ := mul_le_mul_of_nonneg_left (hmgf i hi a) (Real.exp_nonneg _)
        _ = W i a := by
          dsimp only [W]
          rw [ite_eq_right hit, ← Real.exp_add]
          congr 1
          push_cast
          ring
  refine (Finset.sum_le_sum ?_).trans (numerical_weighted_le T A hfit N W
    (Real.exp_nonneg _) (fun a => (hroot a).le) hrow)
  intro b _
  by_cases hit : ε ≤ innovationMax T inc N b
  · simp only [W, ite_eq_left hit, mul_one, le_refl]
  · simp only [W, ite_eq_right hit]
    exact mul_nonneg (numerical_nonneg T A hfit N b) (Real.exp_nonneg _)

/-- The same maximal comparison is the normalized Haar mean of the
Born mass of the original retained prefixes. -/
theorem innovationMax_mean_le [Fintype Level]
    {ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ}
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N : ℕ) (inc : ∀ i, T.Node (i+1) → ℝ) {θ κ ε : ℝ}
    (hθ : 0 ≤ θ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hmgf : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * Real.exp (θ * inc i b.val)) ≤ Real.exp κ) :
    (∫ z, ∑ b : T.Node N, if ε ≤ innovationMax T inc N b then T.mass A ρ N b z else 0
      ∂mixerTupleHaar dimension) ≤ Real.exp ((N : ℝ) * κ - θ * ε) := by
  rw [integral_finsetSum]
  · have h (b : T.Node N) :
        (∫ z, if ε ≤ innovationMax T inc N b then T.mass A ρ N b z else 0 ∂mixerTupleHaar dimension) =
          if ε ≤ innovationMax T inc N b then T.numerical A hfit N b else 0 := by
      by_cases hb : ε ≤ innovationMax T inc N b
      · simpa only [ite_eq_left hb] using T.mass_mean A ρ hfit hρ htrace N b
      · simp only [ite_eq_right hb, integral_zero]
    simp_rw [h]
    exact numerical_innovationMax_le T A hfit N inc hθ hκ hε hmgf
  · intro b _
    by_cases hb : ε ≤ innovationMax T inc N b
    · simp only [ite_eq_left hb]
      exact Continuous.integrable_of_hasCompactSupport (T.continuous_mass A ρ N b) (.of_compactSpace _)
    · simp only [ite_eq_right hb]
      exact integrable_zero _ _ _

/-- A rejected edge occurred on the retained path to this node. -/
def hasRejectedEdge (reject : ∀ i, T.Node (i+1) → Prop) : ∀ i, T.Node i → Prop
  | 0, _ => False
  | i+1, b => hasRejectedEdge reject i (T.parent i b) ∨ reject i b

/-- The union of rejected-edge visits on the original retained paths
costs at most the sum of the full conditional row bounds. -/
theorem numerical_hasRejectedEdge_le (hfit : T.Substochastic A) (N : ℕ)
    (reject : ∀ i, T.Node (i+1) → Prop) {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, if reject i b.val then (T.row A hfit i a).probability b else 0) ≤ η) :
    (∑ b : T.Node N, if hasRejectedEdge T reject N b then T.numerical A hfit N b else 0) ≤ (N : ℝ) * η := by
  let W (i : ℕ) (b : T.Node i) : ℝ :=
    if hasRejectedEdge T reject i b then 1 else ((N : ℝ) - i) * η
  have hstep (i : ℕ) (hi : i < N) (a : T.Node i) :
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) b.val) ≤ W i a := by
    by_cases ha : hasRejectedEdge T reject i a
    · have hb (b : T.Child i a) : hasRejectedEdge T reject (i+1) b.val := by
        simp only [hasRejectedEdge, b.property]
        exact Or.inl ha
      simp only [W, ite_eq_left ha, ite_eq_left (hb _), mul_one]
      exact (T.row A hfit i a).probability_sum_le_one
    · let rest := ((N : ℝ) - (i+1 : ℕ)) * η
      have hrest : 0 ≤ rest := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))) hη
      have hW (b : T.Child i a) : W (i+1) b.val ≤ rest + if reject i b.val then 1 else 0 := by
        simp only [W, hasRejectedEdge, b.property, ha, false_or]
        split_ifs
        · exact le_add_of_nonneg_left hrest
        · simp only [rest, add_zero, le_refl]
      calc
        _ ≤ ∑ b : T.Child i a, (T.row A hfit i a).probability b *
            (rest + if reject i b.val then 1 else 0) := Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hW b) ((T.row A hfit i a).probability_nonneg b)
        _ = (∑ b : T.Child i a, (T.row A hfit i a).probability b) * rest +
            ∑ b : T.Child i a, if reject i b.val then (T.row A hfit i a).probability b else 0 := by
          simp_rw [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ 1 * rest + η := add_le_add
          (mul_le_mul_of_nonneg_right (T.row A hfit i a).probability_sum_le_one hrest) (hrow i hi a)
        _ = W i a := by
          simp only [W, ite_eq_right ha, rest, one_mul, Nat.cast_add, Nat.cast_one]
          ring
  have htotal := numerical_weighted_le T A hfit N W (C := (N : ℝ) * η)
    (mul_nonneg (Nat.cast_nonneg _) hη) (fun a => by simp [W, hasRejectedEdge]) hstep
  apply le_trans (Finset.sum_le_sum fun b _ => ?_) htotal
  by_cases hb : hasRejectedEdge T reject N b <;> simp [W, hb]

/-- A weighted conditional bound on the suffix of the same original
retained tree, preserving the probability already accrued at visit `N`. -/
theorem numerical_suffix_weight_le (hfit : T.Substochastic A) (N K : ℕ)
    (W : ∀ i, T.Node i → ℝ)
    (hrow : ∀ i, N ≤ i → i < N+K → ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) b.val) ≤ W i a) :
    (∑ b : T.Node (N+K), T.numerical A hfit (N+K) b * W (N+K) b) ≤
      ∑ b : T.Node N, T.numerical A hfit N b * W N b := by
  induction K with
  | zero => simp
  | succ K ih =>
    refine le_trans ?_ (ih (fun i hl hi => hrow i hl (by omega)))
    rw [show N + (K + 1) = N + K + 1 by omega]
    rw [← sum_children T (N+K) (fun b => T.numerical A hfit (N+K+1) b * W (N+K+1) b)]
    apply Finset.sum_le_sum
    intro a _
    simp_rw [numerical_child T A hfit, mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow (N+K) (by omega) (by omega) a) (numerical_nonneg T A hfit _ a)

/-- The total numerical mass at a retained visit is at most one. -/
theorem numerical_sum_le_one (hfit : T.Substochastic A) (N : ℕ) :
    ∑ b : T.Node N, T.numerical A hfit N b ≤ 1 := by
  simpa only [mul_one] using numerical_weighted_le T A hfit N (fun _ _ => (1 : ℝ))
    zero_le_one (fun _ => le_rfl) (fun i _ a => by simpa only [mul_one] using (T.row A hfit i a).probability_sum_le_one)

end QG.Scalar.Microscopic.StrictHaarTree
