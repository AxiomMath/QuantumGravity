import QG.Scalar.Scattering.Trees.Vertices.TreeWardPair
import QG.Scalar.Scattering.Trees.Vertices.TreeWardLinearBianchi

/-! Pair-source conservation as the compatibility condition for the finite tree. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι : Type} [DecidableEq ι]

/-- Changing a symmetric top metric coefficient leaves the divergence of the
raised Euler coefficient at that subset unchanged. -/
theorem jetEulerAt_topDivergence_eq (c : Constants) (k : ι → Four)
    (A : Finset ι) (hA : A.Nonempty) (u' u : Finset ι → Mode)
    (hu₀ : u ∅ = 0) (hlo : AgreeBelow A u' u)
    (hs : ∀ i j, (u' A - u A).1 i j = (u' A - u A).1 j i) (j : Index) :
    let d := derivativeMultiplier k
    let E := jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ) ^ 2) (2 : ℂ)⁻¹ 1 d
    (∑ i, d A i * (E u' A).1 i j) = ∑ i, d A i * (E u A).1 i j := by
  dsimp only
  rw [(jetEulerAt_topDelta_symbol c k A hA u' u hu₀ (u' A - u A) hlo.delta hs).2]
  simp only [Prod.fst_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    linearEulerSymbol_bianchi, add_zero]

variable [Fintype ι]

/-- At a non-null pair with a symmetric raised metric source, the canonical
de Donder correction is stationary exactly when that source is conserved. -/
theorem jetPartialTree_pair_stationary_iff (c : Constants) (k : ι → Four) (u : ι → Mode)
    (A : Finset ι) (hA : A.card = 2) (hn : squareMass k A ≠ 0) :
    let d := derivativeMultiplier k
    let α := 2 / (c.vertex : ℂ) ^ 2
    let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
    let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
    let J := E (jetSeed u) A
    (∀ i j, J.1 i j = J.1 j i) →
    (E (jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1) A = 0 ↔
      ∀ j, (∑ i, d A i * J.1 i j) = 0) := by
  let d := derivativeMultiplier k
  let α := 2 / (c.vertex : ℂ) ^ 2
  let w := fun B => (((squareMass k B)⁻¹ : ℝ) : ℂ)
  let E := jetEulerAt (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d
  let J := E (jetSeed u) A
  let f := jetPartialTree (c.vertex : ℂ) α (2 : ℂ)⁻¹ 1 d w u 1
  change (∀ i j, J.1 i j = J.1 j i) →
    (E f A = 0 ↔ ∀ j, (∑ i, d A i * J.1 i j) = 0)
  intro hsym
  refine ⟨?_, jetPartialTree_pair_stationary c k u A hA hn hsym⟩
  intro hstat j
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hA]; decide)
  have hlo : AgreeBelow A f (jetSeed u) := by
    intro B hB
    have hcard : B.card ≠ 2 := by have := Finset.card_lt_card hB; omega
    simp [f, jetPartialTree, hcard]
  have hdiff : f A - jetSeed u A = jetDeDonder (2 : ℂ)⁻¹ (w A) J := by
    simp [f, jetPartialTree, hA, E, J]
  have hsym' (i j : Index) : (f A - jetSeed u A).1 i j = (f A - jetSeed u A).1 j i := by
    rw [hdiff]
    exact jetDeDonder_symm (w A) J hsym i j
  have hdiv : (∑ i, d A i * (E f A).1 i j) = ∑ i, d A i * J.1 i j :=
    jetEulerAt_topDivergence_eq c k A hne f (jetSeed u) (by simp [jetSeed]) hlo hsym' j
  simpa [hstat] using hdiv.symm

end QG.Scalar.Scattering
