import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourCover

/-! Spectral decompositions on the adjacent Newton colour intervals. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields
open private boundedAdd from QG.Spectral.Continuous
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false

private theorem project_disjoint_union {H : Hilbert} (E : Spectrum H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : Disjoint S T) (v : H.E) :
    E.P (S ∪ T) v = E.P S v + E.P T v := by
  rw [← boundedInd E (hS.union hT), ← boundedInd E hS, ← boundedInd E hT,
    ← boundedAdd E (indBB hS) (indBB hT)]
  rw [show ind (S ∪ T) = ind S + ind T from Set.indicator_union_of_disjoint hST _]

/-- A vector in a full boundary window splits into the two adjacent slabs. -/
theorem newton_colour_split_boundary (E : Spectrum completedHilbert) {B : ℝ}
    (hB : 0 < B) (j : ℕ) {v : completedHilbert.E}
    (hv : E.P (rareReturn_outerDyadicBoundaryWindow B j) v = v) :
    v = E.P (rareReturn_outerDyadicSlab B j) v + E.P (rareReturn_outerDyadicSlab B (j + 1)) v := by
  obtain ⟨hI, hDisjoint, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hFix := outer_projection_of_subset E hJ ((hI j).union (hI (j + 1)))
    (newton_colour_adjacent hB j) v
  rw [hv, project_disjoint_union E (hI j) (hI (j + 1)) (hDisjoint (by omega))] at hFix
  exact hFix.symm

/-- On a noninitial slab, the two adjacent windows and the complement of
all windows give the full spectral decomposition. -/
theorem newton_colour_split_slab (E : Spectrum completedHilbert) {B : ℝ}
    (hB : 0 < B) (j : ℕ) {v : completedHilbert.E}
    (hv : E.P (rareReturn_outerDyadicSlab B (j + 1)) v = v) :
    v = E.P (rareReturn_outerDyadicBoundaryWindow B j) v +
      E.P (rareReturn_outerDyadicBoundaryWindow B (j + 1)) v +
      E.P (⋃ k, rareReturn_outerDyadicBoundaryWindow B k)ᶜ v := by
  let I := rareReturn_outerDyadicSlab B
  let J := rareReturn_outerDyadicBoundaryWindow B
  let off := (⋃ k, J k)ᶜ
  obtain ⟨hI, hDisjointI, _, _⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJ, hDisjointJ, _, _⟩ := rareReturn_outerDyadicBoundaryWindow_laws hB
  have hOff : MeasurableSet off := (MeasurableSet.iUnion hJ).compl
  have hOffDisjoint : Disjoint (J j ∪ J (j + 1)) off := by
    refine Set.disjoint_left.mpr fun x hx hOffX => hOffX ?_
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨j, hx⟩
    · exact mem_iUnion.mpr ⟨j + 1, hx⟩
  have hCover : I (j + 1) ⊆ (J j ∪ J (j + 1)) ∪ off := by
    intro x hx
    by_cases hWin : x ∈ ⋃ k, J k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hWin
      left
      rcases newton_colour_adjacent hB k hk with hi | hi
      · right
        have he : k = j + 1 := by
          by_contra hne
          exact Set.disjoint_left.mp (hDisjointI hne) hi hx
        simpa only [he] using hk
      · left
        have he : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hDisjointI (show k + 1 ≠ j + 1 by omega)) hi hx
        simpa only [he] using hk
    · exact Or.inr hWin
  have hFix := outer_projection_of_subset E (hI (j + 1)) (((hJ j).union (hJ (j + 1))).union hOff)
    hCover v
  rw [hv, project_disjoint_union E ((hJ j).union (hJ (j + 1))) hOff hOffDisjoint,
    project_disjoint_union E (hJ j) (hJ (j + 1)) (hDisjointJ (by omega))] at hFix
  exact hFix.symm

end QG.Scalar.Laboratory
