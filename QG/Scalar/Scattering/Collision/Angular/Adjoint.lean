import QG.Scalar.Scattering.Trees.Vertices.Bracket
import QG.Scalar.Scattering.PairComparison.Signed

open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

/-- Exchanging the shells relabels the internal blocks and preserves the
ordinary window on the conserving shell. -/
theorem ordinaryWindow_swap (A : CollisionData) (c : Constants) {r s : ℕ}
    (p : Shell r) (q : Shell s) (h : total p = total q) :
    ordinaryWindow A c q p = ordinaryWindow A c p q := by
  let e := Equiv.sumComm (Fin s) (Fin r)
  have hk : signedLegs q p = -(signedLegs p q ∘ e) := by
    funext a
    cases a <;> simp [e, signedLegs]
  have hmass (B : Finset (PairIndex s r)) :
      squareMass (signedLegs q p) B = squareMass (signedLegs p q) (e.finsetCongr B) := by
    rw [hk, squareMass_neg]
    simp only [squareMass, Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply,
      Function.comp_apply]
  have hmem (B : Finset (PairIndex s r)) :
      B ∈ internal (PairIndex s r) ↔ e.finsetCongr B ∈ internal (PairIndex r s) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Equiv.finsetCongr_apply, Finset.card_map, ← Fintype.card_congr e]
  unfold ordinaryWindow
  rw [← h, Nat.add_comm s r]
  apply congrArg (A.zeta (c.vertex * invariantMass (total p) / A.R (r + s)) * ·)
  exact Finset.prod_equiv e.finsetCongr hmem (fun B _ => by rw [hmass])

/-- The ordinary block of the exchanged shells is the conjugate transpose. -/
theorem ordinaryBlock_adjoint (A : CollisionData) (c : Constants) {r s : ℕ}
    (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) (h : total p = total q) :
    ordinaryBlock A c q p j i = conj (ordinaryBlock A c p q i j) := by
  simp only [ordinaryBlock, ordinaryWindow_swap A c p q h, treeEntry_adjoint c p q i j,
    map_div₀, map_mul, Complex.conj_ofReal, mul_comm (r.factorial : ℝ)]

/-- The pair cosine is symmetric under exchange on the conserving shell
for every choice of spins. -/
theorem pairCos_swap (p q : Shell 2) (i j : Spins 2) (h : total p = total q) :
    pairCos q p j i = pairCos p q i j := by
  unfold pairCos
  rw [← h, real_inner_comm]

/-- The scalar and mixed-pair terms obey the same adjoint identity
for either prescription. -/
theorem pairKernel_adjoint (A : CollisionData) (c : Constants) (full : Bool)
    (p q : Shell 2) (i j : Spins 2) (h : total p = total q) :
    pairKernel A c full q p j i = conj (pairKernel A c full p q i j) := by
  unfold pairKernel
  rw [← h, pairCos_swap p q i j h]
  by_cases hs : allScalar i ∧ allScalar j
  · have hs' : allScalar j ∧ allScalar i := ⟨hs.2, hs.1⟩
    simp only [ite_eq_left hs, ite_eq_left hs', Complex.conj_ofReal]
  · have hs' : ¬(allScalar j ∧ allScalar i) := fun hj => hs ⟨hj.2, hj.1⟩
    have hm : (full ∧ mixedPair j ∧ mixedPair i) ↔ (full ∧ mixedPair i ∧ mixedPair j) := by
      rw [and_comm (a := mixedPair j)]
    have hAdjustment (a : ℝ) :
        (if full ∧ mixedPair j ∧ mixedPair i then a else 0) =
          (if full ∧ mixedPair i ∧ mixedPair j then a else 0) :=
      if_congr hm rfl rfl
    simp only [ite_eq_right hs, ite_eq_right hs', treeEntry_adjoint c p q i j, map_mul,
      map_div₀, map_ofNat, Complex.conj_ofReal]
    rw [hAdjustment]

/-- The prescribed block is adjoint under exchange for all arities and
both prescriptions. -/
theorem prescribedBlock_adjoint (A : CollisionData) (c : Constants) (full : Bool)
    {r s : ℕ} (p : Shell r) (q : Shell s) (i : Spins r) (j : Spins s) (h : total p = total q) :
    prescribedBlock A c full s r q p j i = conj (prescribedBlock A c full r s p q i j) := by
  have hOrd : (if full then ordinaryBlock A c q p j i else 0) =
      conj (if full then ordinaryBlock A c p q i j else 0) := by
    cases full
    · simp
    · exact ordinaryBlock_adjoint A c p q i j h
  rcases r with _ | _ | _ | _ | r <;> rcases s with _ | _ | _ | _ | s
  all_goals
    first
    | exact pairKernel_adjoint A c full p q i j h
    | simp [prescribedBlock, ite_apply, hOrd]

end QG.Scalar.Scattering
