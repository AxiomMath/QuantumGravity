import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumnPairing
import QG.Scalar.Scattering.Trees.Vertices.Reality

/-! Reality of the transported ordinary and marked exit coefficients in
the same spin chart used by the physical crossing. -/

noncomputable section
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private addedMarkBlock_eq_slots from QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick

private theorem fixedTotalSpinCoeff_real (P : Four) {r : ℕ}
    (p : Shell r) (i j : Spins r) :
    conj (fixedTotalSpinCoeff P p i j) = fixedTotalSpinCoeff P p i j := by
  unfold fixedTotalSpinCoeff
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro l _
  cases i l <;> cases j l <;> simp [componentTransport]

private theorem higherOrdinaryBlock_real (A : CollisionData) (c : Constants) (n : ℕ)
    (p : Shell 2) (q : Shell (2+n)) (i : Spins 2) (j : Spins (2+n)) :
    conj (higherOrdinaryBlock A c Set.univ 2 (2+n) p q i j) =
      higherOrdinaryBlock A c Set.univ 2 (2+n) p q i j := by
  by_cases hn : 5 ≤ 2+(2+n)
  · simp only [higherOrdinaryBlock, hn, Set.mem_univ, and_self, ite_true, ordinaryBlock,
      map_div₀, map_mul, Complex.conj_ofReal, treeEntry_real]
  · simp only [higherOrdinaryBlock, hn, false_and, ite_false, Pi.zero_apply, map_zero]

private theorem addedMarkBlock_real (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) :
    conj (addedMarkBlock A c 2 (2+1) p q i j) = addedMarkBlock A c 2 (2+1) p q i j := by
  change conj (addedMarkBlock A c 2 3 p q i j) = addedMarkBlock A c 2 3 p q i j
  simp only [addedMarkBlock_eq_slots, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rcases ha : j a with ⟨u,v⟩ | u
  · simp only [addedMarkSlot, ha]
    split_ifs <;> simp only [map_zero, map_div₀, map_mul, Complex.conj_ofReal, treeEntry_real]
  · simp only [addedMarkSlot, ha, map_zero]

theorem fixedTotalPhysicalMixedOrdinaryEntry_real (A : CollisionData) (c : Constants)
    (n : ℕ) (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex n) :
    conj (fixedTotalPhysicalMixedOrdinaryEntry A c n P u v) =
      fixedTotalPhysicalMixedOrdinaryEntry A c n P u v := by
  simp only [fixedTotalPhysicalMixedOrdinaryEntry, fixedTotalMixedExitCoeff, map_sum, map_mul,
    Complex.conj_ofReal, higherOrdinaryBlock_real, fixedTotalSpinCoeff_real]

theorem fixedTotalPhysicalMixedAddedEntry_real (A : CollisionData) (c : Constants)
    (P : Four) (u : AngularIndex) (v : OrdinaryRestIndex 1) :
    conj (fixedTotalPhysicalMixedAddedEntry A c P u v) =
      fixedTotalPhysicalMixedAddedEntry A c P u v := by
  simp only [fixedTotalPhysicalMixedAddedEntry, fixedTotalMixedExitCoeff, map_sum, map_mul,
    Complex.conj_ofReal, addedMarkBlock_real, fixedTotalSpinCoeff_real]

end QG.Scalar.Scattering
