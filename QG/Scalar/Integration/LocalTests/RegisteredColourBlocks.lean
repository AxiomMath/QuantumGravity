import QG.Scalar.Integration.LocalTests.RegisteredColourInterval
import QG.Scalar.Integration.Splitting.RegisteredColourDiagonal
import QG.Scalar.Integration.Splitting.RegisteredColourClip
import QG.Scalar.Integration.Splitting.RegisteredColourPatch
import QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks

/-! The same colour series on the slab, the full window and its two
disjoint intersections. The diagonal evolves the two intersections
in succession, with exactly the graph of the sum there. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open private slab_upper boundary_upper from QG.Scalar.Integration.Splitting.RegisteredSpeciesBlocks
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev slabSet := rareReturn_outerDyadicSlab
private abbrev window := rareReturn_outerDyadicBoundaryWindow

structure Blocks (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert) (C B : ℝ) where
  slab : ∀ j, Interval c s visible first stage K near T C (slabSet B j)
  full : ∀ j, Interval c s visible first stage K near T C (window B j)
  left : ∀ j, Interval c s visible first stage K near T C (window B j ∩ slabSet B j)
  right : ∀ j, Interval c s visible first stage K near T C (window B j ∩ slabSet B (j + 1))

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {C B : ℝ}

/-- Each interval at j has the same upper energy cutoff available.
Choose its closure once for all times, signs and powers. -/
def blocks (s : Schedule) (hC : 0 ≤ C) (hK : Hidden c visible K C)
    (hNear : Position c first near) (hT : Difference c visible first stage T C) (hB : 0 < B) :
    Blocks c s visible first stage K near T C B :=
  let hI := (rareReturn_outerDyadicSlab_laws hB).1
  let hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  let make {A : Set ℝ} {d : ℝ} (hA : MeasurableSet A) (hd : A ⊆ Iic d) :=
    Classical.choice (close s hC hK hNear hT hA hd)
  { slab := fun j => make (hI j) (slab_upper B hB j)
    full := fun j => make (hJ j) (boundary_upper B hB j)
    left := fun j => make ((hJ j).inter (hI j))
      (inter_subset_left.trans (boundary_upper B hB j))
    right := fun j => make ((hJ j).inter (hI (j+1)))
      (inter_subset_left.trans (boundary_upper B hB j)) }

theorem Interval.inverse {A : Set ℝ} (g : Interval c s visible first stage K near T C A) (t : ℝ) :
    (g.flow t).symm = g.flow (-t) := by
  ext v
  apply (g.flow t).symm_apply_eq.mpr
  rw [stone_add g.stone, add_neg_cancel, stone_zero g.stone]

/-- The bound is chosen before the energy window and before the
clipping level. The two times use the same pair of constants. -/
theorem interval_clip (c : Constants) (s : Schedule) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert)
    (hC : 0 ≤ C) (r : ℕ) (t : ℝ) :
    ∃ L ≥ (1 : ℝ), ∀ {A : Set ℝ} (g : Interval c s visible first stage K near T C A),
      ColourClipBound c r L (g.flow t) ∧ ColourClipBound c r L (g.flow (-t)) := by
  have hC' : 0 ≤ 5 * C := by positivity
  obtain ⟨F, hF, hplus⟩ := colourStone_radialClip_uniform c hC' r t
  obtain ⟨D, _, hminus⟩ := colourStone_radialClip_uniform c hC' r (-t)
  refine ⟨max F D, hF.trans (le_max_left ..), fun {_} g => ?_⟩
  have hp := hplus _ _ g.stone g.core g.step
  have hm := hminus _ _ g.stone g.core g.step
  have bound : ColourClipBound c r (max F D) (g.flow t) := by
    intro n v
    rw [g.inverse]
    exact ⟨(hp n v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)),
      (hm n v).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩
  refine ⟨bound, ?_⟩
  rw [← g.inverse]
  exact fun n v => ⟨(bound n v).2, (bound n v).1⟩

namespace Blocks

variable (D : Blocks c s visible first stage K near T C B)

def diagonal (j : ℕ) (t : ℝ) : Unitary completedHilbert completedHilbert :=
  ((D.left j).flow t).trans ((D.right j).flow t)

/-- The adjacent diagonal uses the same boundary, and reduces the
whole boundary projection, including both sides of the cut. -/
theorem diagonal_laws (hB : 0 < B) (j : ℕ) :
    ∃ G : Spectrum completedHilbert, Stone G (D.diagonal j) ∧ ColourKernelTests c G visible ∧
      (∀ t v, (base c).F.energy.P (window B j) (D.diagonal j t v) =
        D.diagonal j t ((base c).F.energy.P (window B j) v)) ∧
      ∀ v w₀ w₁, Graph (D.left j).generator.operator v w₀ →
        Graph (D.right j).generator.operator v w₁ → Graph G.operator v (w₀ + w₁) := by
  obtain ⟨hI, hApart, _⟩ := rareReturn_outerDyadicSlab_laws hB
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1 j
  have hL := hJ.inter (hI j)
  have hR := hJ.inter (hI (j+1))
  have hDisjoint : Disjoint (window B j ∩ slabSet B j) (window B j ∩ slabSet B (j+1)) :=
    (hApart (Nat.ne_of_lt (Nat.lt_succ_self j))).mono inter_subset_right inter_subset_right
  have leftOff := (D.left j).off hL
  have rightOff := (D.right j).off hR
  obtain ⟨G, hG, hSum⟩ := colourStone_diagonal hL hR hDisjoint
    (D.left j).stone (D.right j).stone leftOff rightOff
  exact ⟨G, hG, (D.left j).kernels.of_sum (D.right j).kernels hSum,
    (colourStone_support_of_kernel (c := c) hJ hG fun _ hv =>
      colour_kernel_off_of_sum hJ hL hR inter_subset_left inter_subset_left
        leftOff rightOff hSum hv).2, hSum⟩

end Blocks

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
