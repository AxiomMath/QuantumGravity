import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy

/-! A weighted survivor sum on the same strict tree and product Haar
law. The weights can depend on the visit and on the actual mass level. -/

noncomputable section

open MeasureTheory
open scoped Classical ComplexOrder Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic.StrictHaarTree

variable {Level : Type*} [Preorder Level] {Edge : Level → Level → Type*} {start : Level}
variable (T : StrictHaarTree Level Edge start) {dimension : Level → ℕ}
variable (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

open private sum_children numerical_child from QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy

private theorem numerical_nonneg (hfit : T.Substochastic A) (N : ℕ) (b : T.Node N) :
    0 ≤ T.numerical A hfit N b := by
  induction N with
  | zero => exact zero_le_one
  | succ N ih =>
    exact mul_nonneg (ih (T.parent N b)) ((T.row A hfit N (T.parent N b)).probability_nonneg _)

/-- A supermartingale inequality at each retained contact bounds
the ordinary numerical first-hit survivor mass at a fixed visit. -/
theorem numerical_survival_le_of_weight (hfit : T.Substochastic A) (N : ℕ)
    (W : ℕ → Level → ℝ) (hW : 0 ≤ W 0 start)
    (hterminal : ∀ b : T.Node N, 1 ≤ W N (T.level N b))
    (hrow : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) (T.level (i+1) b.val)) ≤
        W i (T.level i a)) :
    (∑ b : T.Node N, T.numerical A hfit N b) ≤ W 0 start := by
  have hsum (i : ℕ) (hi : i ≤ N) :
      (∑ a : T.Node i, T.numerical A hfit i a * W i (T.level i a)) ≤ W 0 start := by
    induction i with
    | zero =>
      have hc := Fintype.card_le_one_iff_subsingleton.mpr T.root_unique
      simp only [numerical, T.root_level, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_of_le_one_left hW (Nat.cast_le_one.mpr hc)
    | succ i ih =>
      refine le_trans ?_ (ih (by omega))
      rw [← sum_children T i]
      apply Finset.sum_le_sum
      intro a _
      simp_rw [numerical_child T A hfit, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow i (by omega) a) (numerical_nonneg T A hfit i a)
  refine le_trans (Finset.sum_le_sum fun b _ => ?_) (hsum N le_rfl)
  exact le_mul_of_one_le_right (numerical_nonneg T A hfit N b) (hterminal b)

/-- The weighted numerical estimate bounds the mean of the exact
strict Born mass under the normalized product Haar law. -/
theorem survival_mean_le_of_weight [Fintype Level]
    {ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ}
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N : ℕ) (W : ℕ → Level → ℝ) (hW : 0 ≤ W 0 start)
    (hterminal : ∀ b : T.Node N, 1 ≤ W N (T.level N b))
    (hrow : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b * W (i+1) (T.level (i+1) b.val)) ≤
        W i (T.level i a)) :
    (∫ z, ∑ b : T.Node N, T.mass A ρ N b z ∂mixerTupleHaar dimension) ≤ W 0 start := by
  rw [integral_finsetSum]
  · simp_rw [T.mass_mean A ρ hfit hρ htrace]
    exact numerical_survival_le_of_weight T A hfit N W hW hterminal hrow
  · intro b _
    exact (T.continuous_mass A ρ N b).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- An exponential debit bound on each original retained row gives
exponential first-hit tail in the number of visits. The terminal
price is charged only on surviving paths. -/
theorem survival_mean_le_of_exponential_debit [Fintype Level]
    {ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ}
    (hfit : T.Substochastic A) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N : ℕ) (price : Level → ℝ) (θ κ : ℝ)
    (hterminal : ∀ b : T.Node N, 0 ≤ θ * price (T.level N b))
    (hrow : ∀ i < N, ∀ a : T.Node i,
      (∑ b : T.Child i a, (T.row A hfit i a).probability b *
        Real.exp (θ * (price (T.level (i+1) b.val) - price (T.level i a)))) ≤ Real.exp (-κ)) :
    (∫ z, ∑ b : T.Node N, T.mass A ρ N b z ∂mixerTupleHaar dimension) ≤
      Real.exp (θ * price start - κ * N) := by
  let W (i : ℕ) (l : Level) := Real.exp (θ * price l + κ * ((i : ℝ) - N))
  have hW : W 0 start = Real.exp (θ * price start - κ * N) := by
    simp [W, sub_eq_add_neg]
  rw [← hW]
  refine survival_mean_le_of_weight T A hfit hρ htrace N W (Real.exp_nonneg _) ?_ ?_
  · intro b
    apply Real.one_le_exp
    simpa [W] using hterminal b
  · intro i hi a
    have hfactor (b : T.Child i a) :
        (T.row A hfit i a).probability b * W (i+1) (T.level (i+1) b.val) =
          ((T.row A hfit i a).probability b *
            Real.exp (θ * (price (T.level (i+1) b.val) - price (T.level i a)))) *
             Real.exp (θ * price (T.level i a) + κ * ((i : ℝ) + 1 - N)) := by
      rw [mul_assoc, ← Real.exp_add]
      dsimp only [W]
      congr 1
      apply congrArg Real.exp
      push_cast
      ring
    simp_rw [hfactor, ← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (hrow i hi a) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    dsimp only [W]
    congr 1
    ring

end QG.Scalar.Microscopic.StrictHaarTree
