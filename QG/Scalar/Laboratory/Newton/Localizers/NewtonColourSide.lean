import QG.Scalar.Integration.LocalTests.RegisteredColourBlocks

/-! The diagonal colour flow restricted to either side of its window. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

private theorem colour_sides {B : ℝ} (hB : 0 < B) (j : ℕ) :
    MeasurableSet (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j) ∧
    MeasurableSet (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j + 1)) ∧
    Disjoint (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j)
      (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j + 1)) := by
  obtain ⟨hI, hApart, _⟩ := rareReturn_outerDyadicSlab_laws hB
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  exact ⟨hJ.inter (hI j), hJ.inter (hI (j + 1)),
    (hApart (Nat.ne_of_lt (Nat.lt_succ_self j))).mono inter_subset_right inter_subset_right⟩

private theorem colour_disjoint_project {H : Hilbert} (E : Spectrum H) {A A' : Set ℝ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') (hApart : Disjoint A A')
    {v : H.E} (hv : E.P A v = v) : E.P A' v = 0 := by
  calc
    E.P A' v = (E.P A' * E.P A) v := by
      change E.P A' v = E.P A' (E.P A v)
      rw [hv]
    _ = 0 := by
      rw [← E.inter _ _ hA' hA, Set.disjoint_iff_inter_eq_empty.mp hApart.symm]
      exact (lawZero E MeasurableSet.empty v).mp measure_empty

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
  {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert} {C B : ℝ}

/-- A vector in the left intersection remains there through the left flow,
so the right factor of the diagonal fixes its image. -/
theorem newton_colour_left (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ) (t : ℝ) {v : completedHilbert.E}
    (hv : (base c).F.energy.P
      (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B j) v = v) :
    D.diagonal j t v = (D.left j).flow t v := by
  obtain ⟨hL, hR, hApart⟩ := colour_sides hB j
  have hFlow := ((D.left j).support hL).2 t v
  rw [hv] at hFlow
  change (D.right j).flow t ((D.left j).flow t v) = (D.left j).flow t v
  exact ((D.right j).support hR).1 t _
    (colour_disjoint_project (base c).F.energy hL hR hApart hFlow)

/-- The left factor of the diagonal fixes a vector in the right intersection. -/
theorem newton_colour_right (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ) (t : ℝ) {v : completedHilbert.E}
    (hv : (base c).F.energy.P
      (rareReturn_outerDyadicBoundaryWindow B j ∩ rareReturn_outerDyadicSlab B (j + 1)) v = v) :
    D.diagonal j t v = (D.right j).flow t v := by
  obtain ⟨hL, hR, hApart⟩ := colour_sides hB j
  have hOff := colour_disjoint_project (base c).F.energy hR hL hApart.symm hv
  change (D.right j).flow t ((D.left j).flow t v) = (D.right j).flow t v
  rw [((D.left j).support hL).1 t v hOff]

end QG.Scalar.Laboratory
