import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import QG.Scalar.Scattering.Collision.Occupation.Symmetrized

/-! Relabeling acts simultaneously on the external momenta, modes and
coefficient variables. The coefficient orders come from arbitrary Finset lists. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem partialTree_relabel (e : ι ≃ κ) (c : Constants) (k : κ → Four)
    (u : κ → Mode) (j : ℕ) (t : κ → ℝ) :
    partialTree c k u j t = partialTree c (k ∘ e) (u ∘ e) j (t ∘ e) := by
  induction j generalizing t with
  | zero =>
    funext z
    simp only [partialTree]
    exact (e.sum_comp (fun i => insertWave k {i} (u i) t z)).symm.trans
      (Finset.sum_congr rfl fun i _ => by simp [insertWave])
  | succ j ih =>
    let v := partialTree c (k ∘ e) (u ∘ e) j
    have hE : ContDiffAt ℝ ∞ (euler c ∘ v) 0 :=
      smooth_euler c v 0 (smooth_partialTree_fixed c _ _ j) (partialTree_zero c _ _ j 0)
    have heuler (A : Finset ι) :
        coefficient (A.map e.toEmbedding) (euler c ∘ partialTree c k u j) =
          coefficient A (euler c ∘ v) := by
      have hp : euler c ∘ partialTree c k u j = fun t => (euler c ∘ v) (t ∘ e) :=
        funext fun t => congrArg (euler c) (ih t)
      rw [hp]
      exact coefficient_invariant e A _ hE
    funext z
    simp only [partialTree, ih t]
    apply congrArg (partialTree c (k ∘ e) (u ∘ e) j (t ∘ e) z + ·)
    have hmap := Finset.powersetCard_map e.toEmbedding (j+2) Finset.univ
    rw [Finset.map_univ_equiv] at hmap
    rw [hmap, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro A _
    change insertWave k (A.map e.toEmbedding)
      (deDonder (squareMass k (A.map e.toEmbedding))
        (coefficient (A.map e.toEmbedding) (euler c ∘ partialTree c k u j))) t z = _
    rw [heuler A]
    simp only [v, insertWave, squareMass, Finset.prod_map, Finset.sum_map,
      Equiv.toEmbedding_apply, Function.comp_apply]

theorem tree_relabel (e : ι ≃ κ) (c : Constants) (k : κ → Four) (u : κ → Mode) :
    tree c k u = tree c (k ∘ e) (u ∘ e) := by
  let j := Fintype.card ι - 3
  let v := partialTree c (k ∘ e) (u ∘ e) j
  have hL : ContDiffAt ℝ ∞ (lagrangian c ∘ v) 0 :=
    smooth_lagrangian c v 0 (smooth_partialTree_fixed c _ _ j) (partialTree_zero c _ _ j 0)
  have he := coefficient_invariant e Finset.univ _ hL
  rw [Finset.map_univ_equiv] at he
  have hp : lagrangian c ∘ partialTree c k u j = fun t => (lagrangian c ∘ v) (t ∘ e) :=
    funext fun t => congrArg (lagrangian c) (partialTree_relabel e c k u j t)
  rw [← hp] at he
  unfold tree
  rw [← Fintype.card_congr e]
  exact he

theorem treeEntry_permutation (c : Constants) (r s : ℕ) :
    PermutationKernel (treeEntry (r := r) (s := s) c) := by
  intro σ τ p q i j
  let e := Equiv.sumCongr σ τ
  have hk : signedLegs (p ∘ σ) (q ∘ τ) = signedLegs p q ∘ e := by
    funext a
    cases a <;> rfl
  let u := Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  have hu : Sum.elim (fun a => basisMode ((p ∘ σ) a) ((i ∘ σ) a))
      (fun b => basisMode ((q ∘ τ) b) ((j ∘ τ) b)) = u ∘ e := by
    funext a
    cases a <;> rfl
  unfold treeEntry
  rw [hk, hu]
  exact (tree_relabel e c _ u).symm

end QG.Scalar.Scattering
