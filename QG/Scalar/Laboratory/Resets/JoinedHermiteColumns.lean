import QG.Scalar.Laboratory.Resets.JoinedHermite

/-! Group the finite Hermite support by the original memory occupations. -/

noncomputable section
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Approximation Recognition Witness
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

variable {n m : ℕ}

/-- Every joined Hermite polynomial has a finite expansion in orthonormal
memory Hermite columns, and field lowering uses those same columns. -/
theorem joinedHermite_columns
    (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (hC : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    (p : CorePoly (n+m)) :
    ∃ (s : Finset (Occupation m)) (q : s → CorePoly n),
      (show (oscillatorSpace (n+m)).E from coordL2 (schwartzRealize one_pos p)) =
        ∑ j : s, C.pair (coordL2 (schwartzRealize one_pos (q j))) (cBasis m j) ∧
      ∀ i : Fin n, normalizedLower (Fin.castAdd m i) (schwartzRealize one_pos p) =
        ∑ j : s, C.pair (normalizedLower i (schwartzRealize one_pos (q j))) (cBasis m j) := by
  classical
  let B := (polyBasis one_pos (coordinateId (n+m))).reindex (joinOccupationEquiv n m).symm
  let c := B.repr p
  let a := c.support.image Prod.fst
  let b := c.support.image Prod.snd
  let q (j : b) : CorePoly n := ∑ k ∈ a, c (k, j.1) • unitPoly one_pos (coordinateId n) k
  have hs : c.support ⊆ a ×ˢ b := by
    intro j hj
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hj, Finset.mem_image_of_mem _ hj⟩
  have hB (a : Occupation n) (b : Occupation m) :
      B (a,b) = unitPoly one_pos (coordinateId (n+m)) (joinOccupation a b) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, polyBasis_apply]
    rfl
  have hp : p = ∑ j ∈ a ×ˢ b, c j • B j := by
    calc
      p = ∑ j ∈ c.support, c j • B j := by
        simpa only [c, Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr p).symm
      _ = _ := Finset.sum_subset hs fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
  have h (T : CorePoly (n+m) →ₗ[ℂ] (oscillatorSpace (n+m)).E)
      (L : CorePoly n →ₗ[ℂ] (oscillatorSpace n).E)
      (h₀ : ∀ a b, T (B (a,b)) = C.pair (L (unitPoly one_pos (coordinateId n) a)) (cBasis m b)) :
      T p = ∑ j : b, C.pair (L (q j)) (cBasis m j) := by
    conv_lhs => rw [hp]
    simp only [map_sum, map_smul, Finset.sum_product, h₀]
    rw [Finset.sum_comm]
    simp only [q, map_sum, map_smul]
    rw [← Finset.sum_attach b]
    apply Finset.sum_congr rfl
    intro j _
    change _ = pairWith C (cBasis m j) (∑ k ∈ a, c (k, j.1) • L (unitPoly one_pos (coordinateId n) k))
    simp only [map_sum, map_smul]
    rfl
  refine ⟨b, q, ?_, fun i => ?_⟩
  · apply h (core one_pos (coordinateId (n+m))) (core one_pos (coordinateId n))
    intro a b
    rw [hB, ← occupationBasis_apply, ← occupationBasis_apply, hC]
  · simp only [normalizedLower_realize]
    apply h ((core one_pos (coordinateId (n+m))).comp (annihilate 1 (Fin.castAdd m i)))
      ((core one_pos (coordinateId n)).comp (annihilate 1 i))
    intro a b
    rw [hB]
    exact joinedHermite_lower_left C hC a b i

end QG.Scalar.Laboratory
