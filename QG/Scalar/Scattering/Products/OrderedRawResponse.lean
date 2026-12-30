import QG.Scalar.Scattering.Products.OrderedResponse

/-! The removal identity for the raw coefficients of an increasing mark product. -/

noncomputable section

open Finset

namespace QG.Scalar.Scattering

open ScalarModel

variable {ι : Type} [LinearOrder ι] {H : Hilbert}

local notation "LM" => H.E →ₗ[ℂ] H.E

/-- The response of an increasing product is the sum of single removals and
ordered pair removals. The commutation identities are needed only on raw coefficients. -/
theorem orderedRawResponse (X D : ι → LM) (B : ι → ι → LM) (L : LM)
    {a : Finset ι → H.E} (hZero : L (a ∅) = 0)
    (hProduct : ∀ A i, (∀ j ∈ A, i < j) → a (insert i A) = X i (a A))
    (hLX : ∀ A i, (∀ j ∈ A, i < j) →
      L (X i (a A)) = X i (L (a A)) + D i (a A))
    (hXD : ∀ A i, (∀ k ∈ A, i < k) → ∀ j,
      X i (D j (a A)) = D j (X i (a A)) + B i j (a A))
    (hXB : ∀ A i, (∀ l ∈ A, i < l) → ∀ j k,
      X i (B j k (a A)) = B j k (X i (a A))) :
    ∀ A, L (a A) = orderedResponse D B a A := by
  have hInsert (A : Finset ι) (i : ι) (hMin : ∀ j ∈ A, i < j) :
      orderedResponse D B a (insert i A) = X i (orderedResponse D B a A) + D i (a A) := by
    have hi : i ∉ A := fun h => (lt_irrefl i) (hMin i h)
    have hFilter : (insert i A).filter (· < i) = ∅ := by
      refine filter_false_of_mem fun j hj => ?_
      rcases mem_insert.mp hj with rfl | hj
      · exact lt_irrefl _
      · exact (hMin j hj).not_gt
    unfold orderedResponse
    rw [sum_insert hi, erase_insert hi, hFilter, sum_empty, add_zero, map_sum,
      add_comm (D i (a A))]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hij := hMin j hj
    have hiErase : i ∉ A.erase j := fun h => hi (erase_subset _ _ h)
    have hMinSub (S : Finset ι) (hS : S ⊆ A) : ∀ k ∈ S, i < k :=
      fun k hk => hMin k (hS hk)
    have hMinErase := hMinSub (A.erase j) (erase_subset _ _)
    have hPairs :
        (∑ k ∈ A.filter (· < j), B k j (a ((insert i (A.erase j)).erase k))) =
          X i (∑ k ∈ A.filter (· < j), B k j (a ((A.erase j).erase k))) := by
      rw [map_sum]
      apply sum_congr rfl
      intro k hk
      have hik := hMin k (mem_filter.mp hk).1
      have hMinRest := hMinSub ((A.erase j).erase k) ((erase_subset _ _).trans (erase_subset _ _))
      rw [erase_insert_of_ne hik.ne, hProduct _ _ hMinRest, hXB _ _ hMinRest]
    have hiFilter : i ∉ A.filter (· < j) := fun h => hi (mem_filter.mp h).1
    rw [filter_insert, ite_eq_left hij, sum_insert hiFilter, erase_insert_of_ne hij.ne,
      erase_insert hiErase, hProduct _ _ hMinErase, hPairs, map_add, hXD _ _ hMinErase]
    exact (add_assoc _ _ _).symm
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hA : A.Nonempty
    · let i := A.min' hA
      have hi : i ∈ A := min'_mem A hA
      have hMin (j : ι) (hj : j ∈ A.erase i) : i < j :=
        lt_of_le_of_ne (min'_le A j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      have hRest := ih (A.erase i) (erase_ssubset hi)
      rw [← insert_erase hi, hProduct _ _ hMin, hLX _ _ hMin, hRest, hInsert _ _ hMin]
    · rw [not_nonempty_iff_eq_empty.mp hA]
      simpa [orderedResponse] using hZero

end QG.Scalar.Scattering
