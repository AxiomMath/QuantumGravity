import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Order.Preorder.Finite

/-! The unique linearly differentiated term in the multivariate chain
rule, and the distribution of spatial orders in all remaining terms. -/

namespace QG.Scalar.Geometry.Dirichlet

variable {n : ℕ}

def singleBlock (hn : 0 < n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint _ _ _ _ h := (h (Subsingleton.elim _ _)).elim
  cover i := ⟨0, i, rfl⟩

theorem sum_partSize (p : OrderedFinpartition n) :
    ∑ i, p.partSize i = n := by
  simpa using p.sum_sigma_eq_sum (fun _ => (1 : ℕ))

theorem eq_singleBlock (hn : 0 < n) (p : OrderedFinpartition n) (hp : p.length = 1) :
    p = singleBlock hn := by
  have hsum := sum_partSize p
  rcases p with ⟨l, q, hq, e, he, hm, hd, hc⟩
  change l = 1 at hp
  subst l
  change ∑ i, q i = n at hsum
  have heq : q = fun _ => n := by
    funext i
    rw [Subsingleton.elim i 0]
    simpa using hsum
  subst q
  have hem : e = fun _ => id := funext fun i => (he i).eq_id
  subst e
  rfl

theorem partSize_pair (p : OrderedFinpartition n) {i j : Fin p.length} (h : i ≠ j) :
    p.partSize i + p.partSize j ≤ n := by
  have hs : ({i, j} : Finset (Fin p.length)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset hs (f := p.partSize)
  simpa [Finset.sum_pair h, sum_partSize] using hle

/-- In every nonlinear chain-rule term there is one distinguished factor.
Each other factor takes at most half the total order. -/
theorem nonlinear_block_orders (hn : 0 < n) (p : OrderedFinpartition n)
    (hp : p ≠ singleBlock hn) :
    2 ≤ p.length ∧ ∃ j, p.partSize j < n ∧ ∀ i, i ≠ j → 2 * p.partSize i ≤ n := by
  have hl : 2 ≤ p.length := by
    have h := p.length_pos hn
    have hne : p.length ≠ 1 := fun h₁ => hp (eq_singleBlock hn p h₁)
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ p.partSize
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨hl, j, ?_, ?_⟩
  · have hi : ∃ i : Fin p.length, i ≠ j := by
      let a : Fin p.length := ⟨0, by omega⟩
      let b : Fin p.length := ⟨1, by omega⟩
      by_cases ha : a = j
      · exact ⟨b, ha ▸ (show b ≠ a from fun he => by cases Fin.mk.inj he)⟩
      exact ⟨a, ha⟩
    obtain ⟨i, hi⟩ := hi
    have ht := partSize_pair p hi
    have hi' := p.partSize_pos i
    omega
  · intro i hi
    have ht := partSize_pair p hi
    have h := hj i (Finset.mem_univ _)
    omega

end QG.Scalar.Geometry.Dirichlet
