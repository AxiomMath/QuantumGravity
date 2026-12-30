import QG.Approximation.Regulators.Bands

/-! Every pair of positive occupation lists has the same Hilbert dimension. This also supplies the placements used before the first eligible test. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

theorem occ_infinite (A : Counts) : Infinite (Occupation (A.g+A.s)) :=
  Infinite.of_injective (fun n : ℕ => fun _ : Fin (A.g+A.s) => n)
    (fun _ _ h => congrFun h ⟨0,Nat.add_pos_left A.hg _⟩)

def transferCounts (c : Constants) (A B : Counts) :
    Unitary (oscillatorSpace (A.g+A.s)) (oscillatorSpace (B.g+B.s)) := by
  letI := occ_infinite A
  letI := occ_infinite B
  let e : Occupation (A.g+A.s) ≃ Occupation (B.g+B.s) := nonempty_equiv_of_countable.some
  let b := occupationBasis c.quantum (coordinates (B.g+B.s))
  let d := HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,b.dense_span])
  exact (occupationBasis c.quantum (coordinates (A.g+A.s))).repr.trans d.repr.symm

end QG.Approximation
