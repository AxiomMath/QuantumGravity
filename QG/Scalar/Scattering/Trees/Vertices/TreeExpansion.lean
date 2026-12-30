import QG.Scalar.Scattering.Trees.Vertices.TreeSmooth
import QG.Scalar.Scattering.Trees.Vertices.Multilinearity
import QG.Scalar.Scattering.Trees.Vertices.Homogeneous

/-! Multilinearity of the tree amplitude and its expansion in spin components. -/

noncomputable section
open scoped Matrix.Norms.Frobenius ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

/-- At fixed momenta, the tree amplitude is multilinear over the real mode spaces. -/
theorem tree_multilinear {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : Constants) (k : ι → Four) :
    ∃ L : MultilinearMap ℝ (fun _ : ι => Mode) ℂ, ∀ u, tree c k u = L u :=
  multilinear_of_scaling (tree c k) ((smooth_tree_modes c k).differentiable (by simp))
    (tree_diagonal c k)

/-- Expanding the incoming and outgoing modes gives the sum of spin entries
weighted by one coefficient for each external slot. -/
theorem tree_spin_expansion {r s : ℕ} (c : Constants) (p : Shell r) (q : Shell s)
    (a : Fin r → Component → ℝ) (b : Fin s → Component → ℝ) :
    tree c (signedLegs p q)
        (Sum.elim (fun l => ∑ t, a l t • basisMode (p l) t)
          (fun l => ∑ t, b l t • basisMode (q l) t)) =
      ∑ i : Spins r, ∑ j : Spins s,
        ((∏ l, b l (j l) : ℝ) : ℂ) * treeEntry c p q i j * ((∏ l, a l (i l) : ℝ) : ℂ) := by
  let g : PairIndex r s → Component → Mode := Sum.elim (fun l => basisMode (p l))
    (fun l => basisMode (q l))
  let w : PairIndex r s → Component → ℝ := Sum.elim a b
  have hinput : Sum.elim (fun l => ∑ t, a l t • basisMode (p l) t)
      (fun l => ∑ t, b l t • basisMode (q l) t) = fun l => ∑ t, w l t • g l t := by
    funext l
    cases l <;> rfl
  obtain ⟨L, hL⟩ := tree_multilinear c (signedLegs p q)
  rw [hinput, hL, multilinear_sum_expansion]
  let E : Spins r × Spins s ≃ (PairIndex r s → Component) :=
    (Equiv.sumArrowEquivProdArrow (Fin r) (Fin s) Component).symm
  rw [← E.sum_comp (fun j => (∏ l, w l (j l)) • L (fun l => g l (j l))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw : (∏ l, w l (E (i, j) l)) = (∏ l, a l (i l)) * ∏ l, b l (j l) :=
    Fintype.prod_sum_type _
  have hg : (fun l => g l (E (i, j) l)) =
      Sum.elim (fun l => basisMode (p l) (i l)) (fun l => basisMode (q l) (j l)) := by
    funext l
    cases l <;> rfl
  rw [hw, hg, ← hL, ← treeEntry, Complex.real_smul, Complex.ofReal_mul]
  ac_rfl

end QG.Scalar.Scattering
