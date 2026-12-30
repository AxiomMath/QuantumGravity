import QG.Scalar.Laboratory.Dials.DialOrderedBlocks

/-! Transport support in a finite union of ordered physical blocks. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private AmbientSector sectorRep from QG.Boson.Completion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison

private theorem dialOrderedRep_zero (n : ℕ) :
    sectorRep ((0 : dialOrderedSpace n) : AmbientSector n) =ᵐ[volume] 0 := by
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Spins n)) 2
    (volume : Measure (Shell n))] with k hk
  exact congrArg WithLp.ofLp hk

private theorem dialOrderedRep_sub {n : ℕ} (v u : dialOrderedSpace n) :
    sectorRep ((v - u : dialOrderedSpace n) : AmbientSector n) =ᵐ[volume]
      sectorRep (v : AmbientSector n) - sectorRep (u : AmbientSector n) := by
  filter_upwards [Lp.coeFn_sub (v : AmbientSector n) (u : AmbientSector n)] with k hk
  exact congrArg WithLp.ofLp hk

/-- A finite collection of product blocks needs no disjointness hypothesis. A
commuting identical-leg operation preserves its union on arbitrary ordered waves. -/
theorem dialOrderedMap_preserves_finite_union {I : Type*} {n : ℕ}
    (S : I → Fin n → Set Space3) (hS : ∀ r i, MeasurableSet (S r i))
    (A : dialScreen →L[ℂ] dialScreen)
    (hA : ∀ r i v, A (dialScreenMask (hS r i) v) = dialScreenMask (hS r i) (A v))
    (t : Finset I) (v : dialOrderedSpace n)
    (hv : ∀ᵐ k ∂volume, (∀ j ∈ t, k ∉ univ.pi (S j)) → sectorRep (v : AmbientSector n) k = 0) :
    ∀ᵐ k ∂volume, (∀ j ∈ t, k ∉ univ.pi (S j)) →
      sectorRep (dialOrderedMap A n v : AmbientSector n) k = 0 := by
  classical
  induction t using Finset.induction_on generalizing v with
  | empty =>
    have hz : v = 0 := by
      apply Subtype.ext
      apply ambient_eq
      filter_upwards [hv, dialOrderedRep_zero n] with k hk h0
      rw [h0]
      exact hk (by simp)
    rw [hz, map_zero]
    exact (dialOrderedRep_zero n).mono fun _ hz' _ => hz'
  | insert r t _ ih =>
    let u := dialOrderedMask (hS r) v
    have hu : ∀ᵐ k ∂volume, k ∉ univ.pi (S r) → sectorRep (u : AmbientSector n) k = 0 := by
      filter_upwards [dialOrderedMask_rep (hS r) v] with k hk hOut
      change sectorRep (u : AmbientSector n) k = _ at hk
      rwa [indicator_of_notMem hOut] at hk
    have hw : ∀ᵐ k ∂volume, (∀ j ∈ t, k ∉ univ.pi (S j)) →
        sectorRep ((v - u : dialOrderedSpace n) : AmbientSector n) k = 0 := by
      filter_upwards [hv, dialOrderedRep_sub v u, dialOrderedMask_rep (hS r) v] with k hk hs hu' hOut
      change sectorRep (u : AmbientSector n) k = _ at hu'
      rw [hs, Pi.sub_apply, hu']
      by_cases hIn : k ∈ univ.pi (S r)
      · rw [indicator_of_mem hIn, sub_self]
      · rw [indicator_of_notMem hIn, sub_zero]
        exact hk fun j hj => (Finset.mem_insert.mp hj).elim (fun h => by simpa only [h] using hIn) (hOut j)
    have hU := dialOrderedMap_preserves_block (hS r) A (hA r) u hu
    have hW := ih (v - u) hw
    have hSub := dialOrderedRep_sub (dialOrderedMap A n v) (dialOrderedMap A n u)
    rw [← map_sub] at hSub
    filter_upwards [hU, hW, hSub] with k hku hkw hks hOut
    rw [Pi.sub_apply, hku (hOut r (Finset.mem_insert_self r t)), sub_zero] at hks
    rw [← hks]
    exact hkw fun j hj => hOut j (Finset.mem_insert_of_mem hj)

end QG.Scalar.Laboratory
