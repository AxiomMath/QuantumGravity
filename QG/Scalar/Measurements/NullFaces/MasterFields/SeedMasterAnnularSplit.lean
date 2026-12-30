import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Finite smooth localization of a compactly supported radial profile. -/

noncomputable section

open Set
open scoped BigOperators ContDiff Manifold

namespace QG.Scalar.Laboratory

set_option autoImplicit false

/-- A finite open subcover of the support gives a smooth splitting whose
summands stay within the original support and their assigned open sets. -/
theorem seedMasterAnnularSplit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type} {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (U : ι → Set ℝ) (hU : ∀ i, IsOpen (U i)) (hCover : ∀ r ∈ tsupport f, ∃ i, r ∈ U i) :
    ∃ (n : ℕ) (i : Fin n → ι) (g : Fin n → ℝ → E),
      (∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ tsupport f ∩ U (i j)) ∧
      ∀ r, f r = ∑ j, g j r := by
  classical
  have hCompact : IsCompact (tsupport f) := hk
  have hUnion : tsupport f ⊆ ⋃ i, U i := fun r hr => mem_iUnion.mpr (hCover r hr)
  obtain ⟨s,hs⟩ := hCompact.elim_finite_subcover U hU hUnion
  let n := Fintype.card (↥s)
  let e := (Fintype.equivFin (↥s)).symm
  let i (j : Fin n) : ι := (e j).val
  have hFiniteCover : tsupport f ⊆ ⋃ j, U (i j) := by
    intro r hr
    obtain ⟨a,ha,hr'⟩ := mem_iUnion₂.mp (hs hr)
    obtain ⟨j,hj⟩ := e.surjective (⟨a,ha⟩ : ↥s)
    exact mem_iUnion.mpr ⟨j,by simpa only [i,hj] using hr'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ)
    (isClosed_tsupport f) (fun j => U (i j)) (fun j => hU (i j)) hFiniteCover
  let g (j : Fin n) (r : ℝ) := ρ j r • f r
  refine ⟨n,i,g,?_,?_⟩
  · intro j
    exact ⟨(contMDiff_iff_contDiff.mp (ρ j).contMDiff).smul hf,
      subset_inter (tsupport_smul_subset_right _ _) ((tsupport_smul_subset_left _ _).trans (hρ j))⟩
  · intro r
    by_cases hr : r ∈ tsupport f
    · have hSum : ∑ j, ρ j r = 1 := ρ.sum_finsupport' r hr (Finset.subset_univ _)
      change f r = ∑ j, ρ j r • f r
      rw [← Finset.sum_smul,hSum,one_smul]
    · simp [g,image_eq_zero_of_notMem_tsupport hr]

end QG.Scalar.Laboratory
