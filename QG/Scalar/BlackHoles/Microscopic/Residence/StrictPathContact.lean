import QG.Scalar.BlackHoles.Microscopic.Residence.ContactReflection
import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathDiscrepancy

/-! Contact interfaces for the strict path and first-zero estimates. -/

noncomputable section

open scoped BigOperators Classical ComplexOrder Matrix

namespace QG.Scalar.Microscopic

/-- The one-outcome instrument for the vacuum port of a reciprocal contact. -/
def reciprocalContactZeroInstrument {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ^ 2 ≤ 1) :
    HaarInstrument n PUnit where
  effect _ := Matrix.diagonal fun i => ((c i ^ 2 : ℝ) : ℂ)
  effect_pos _ := Matrix.posSemidef_diagonal_iff.mpr fun i => by
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sq_nonneg (c i))
  remainder_pos := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    have h : (1 : Matrix (Fin n) (Fin n) ℂ) -
        Matrix.diagonal (fun i => ((c i ^ 2 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => 1 - ((c i ^ 2 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h, Matrix.posSemidef_diagonal_iff]
    intro i
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (hc i))

/-- The first-zero word uses exactly the vacuum-port Born mass of the
mixed reciprocal contact. -/
theorem reciprocalContactZeroInstrument_wordMass {n : ℕ} {κ : Type*}
    [Fintype κ] [DecidableEq κ] {c : Fin n → ℝ} {A : Matrix κ (Fin n) ℂ}
    (hc : ∀ i, c i ^ 2 ≤ 1) (hzero : ∀ i, c i = 1 → ∀ k, A k i = 0)
    (u : LevelMixer n) (V : Matrix κ κ ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    let Z := (mixedReciprocalContact c A u.val V).toBlocks₁₁
    (reciprocalContactZeroInstrument c hc).wordMass X u PUnit.unit = (Matrix.trace (Z * X * Zᴴ)).re := by
  dsimp only [HaarInstrument.wordMass, reciprocalContactZeroInstrument]
  conv_rhs => rw [Matrix.trace_mul_cycle, mixedReciprocalContact_zero_effect hzero u.property V]

/-- Any injection of retained children into their source's finite contact
row inherits the positive remainder. -/
theorem StrictHaarTree.substochastic_of_rowEmbedding {Level : Type*} [Preorder Level]
    {Edge : Level → Level → Type*} {start : Level} (T : StrictHaarTree Level Edge start)
    {dimension : Level → ℕ} {Word : Level → Type*} [∀ s, Fintype (Word s)]
    (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)
    (row : ∀ s, HaarInstrument (dimension s) (Word s))
    (index : ∀ i (a : T.Node i), T.Child i a ↪ Word (T.level i a))
    (heffect : ∀ i a (b : T.Child i a),
      (row (T.level i a)).effect (index i a b) =
        (T.childMatrix A i a b)ᴴ * T.childMatrix A i a b) : T.Substochastic A := by
  intro i a
  let I := row (T.level i a)
  let words := Finset.univ.map (index i a)
  have hw : (∑ w ∈ words, I.effect w) =
      ∑ b : T.Child i a, (T.childMatrix A i a b)ᴴ * T.childMatrix A i a b := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun b _ => heffect i a b
  have hrest : (∑ w ∈ Finset.univ \ words, I.effect w).PosSemidef :=
    Matrix.posSemidef_sum _ fun w _ => I.effect_pos w
  rw [← hw]
  have heq := Finset.sum_sdiff (Finset.subset_univ words) (f := I.effect)
  have he : (1 - ∑ w, I.effect w) + (∑ w ∈ Finset.univ \ words, I.effect w) =
      1 - ∑ w ∈ words, I.effect w := by
    rw [← heq]
    abel
  rw [← he]
  exact I.remainder_pos.add hrest

end QG.Scalar.Microscopic
