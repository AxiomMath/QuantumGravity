import QG.Scalar.Integration.LocalTests.RegisteredRawColours
import QG.Scalar.Fields.Occupation.OccupiedSoft
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingOuterGuard

/-! The installed closed colours fix the occupied ultrasoft column at
the slabs and at all three pieces of the corrected boundary action. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow (narrow wide narrow_borel wide_borel)
open RegisteredSubtraction (middle)
open private occupied_soft_multiplier occupied_soft_number from QG.Scalar.Fields.Occupation.OccupiedSoft

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B t : ℝ} {v : completedHilbert.E}

set_option backward.isDefEq.respectTransparency false in
private theorem Interval.soft_kernel {A : Set ℝ} (g : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    Graph g.generator.operator v 0 := by
  let E := (base c).F.energy
  let u (n : ℕ) : completedHilbert.E := (compressionInput (base c) n n v).val
  apply rareReturn_outer_generator_zero_of_limits (G := g.generator) (vCut := u) (gCut := fun _ => 0)
    (collisionCore_project_tendsto (base c) v)
  · refine Eventually.of_forall fun n => ?_
    let w := E.P A (u n)
    have hCount := occupied_soft_number (x := base c) completedSectors rfl n hv
    have hEnergy := OccupiedSoftColumn.energyProjection (x := base c)
      completedSectors rfl (measurableSet_Iic (a := (n : ℝ))) hCount
    have hw : OccupiedSoftColumn (x := base c) c completedSectors t w :=
      OccupiedSoftColumn.energyProjection (x := base c) completedSectors rfl hA hEnergy
    have hCommon (j : ℕ) : commonTerm c visible stage K n j w = 0 := by
      let D : Op completedHilbert := outerVisibleCarrierProjection completedSectors c visible j stage
      have hD : D w = 0 := (rareReturn_outgoing_outer_soft_guards (x := base c)
        completedSectors visible j stage (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ)) hw).1
      change D (K n j (D w)) = 0
      rw [hD, map_zero, map_zero]
    have hSubtracted (j : ℕ) : subtractedTerm c s visible stage near (middle c visible stage) T j w = 0 := by
      let price := (stage j : ℝ) ^ (-(3 / 4) : ℝ)
      let P : Op completedHilbert := outerSubtractionProjection completedSectors c visible (r j) price
      let M := middle c visible stage j
      let R (z : completedHilbert.E) := P (near j (M (T j (M (near j (P z))))))
      have hR {f : ℝ → ℂ} (hf : IsBoundedBorel f) : R (E.bounded f w) = 0 := by
        have hP : P (E.bounded f w) = 0 :=
          (rareReturn_outgoing_outer_soft_guards (x := base c) completedSectors visible j stage
            (r j) price (occupied_soft_multiplier (x := base c) completedSectors rfl hf hw)).2
        change P (near j (M (T j (M (near j (P (E.bounded f w))))))) = 0
        rw [hP]
        simp only [map_zero]
      let N (e : ℝ) := narrow c s j e * narrow c s j e
      let W := wide c j
      change (1 / 2 : ℂ) • (E.bounded N (R (E.bounded W w)) +
        E.bounded W (R (E.bounded N w))) = 0
      rw [hR (f := W) (wide_borel c j), hR (f := N) (bbMul (narrow_borel c s j) (narrow_borel c s j)),
        map_zero, map_zero, add_zero, smul_zero]
    have hRead := g.series n n (u n) (compressionInput_energy (x := base c) n n v)
      (compressionInput_count (x := base c) n n v)
    change Graph g.generator.operator (u n) (E.P A
      ((∑' j, if visible ≤ j then commonTerm c visible stage K n j w else 0) +
        ∑' j, if first ≤ j then subtractedTerm c s visible stage near (middle c visible stage) T j w else 0)) at hRead
    simpa only [hCommon, hSubtracted, ite_self, tsum_zero, add_zero, map_zero] using hRead
  · exact Eventually.of_forall fun _ => rfl

private theorem Installed.soft_fixes {V : Unitary completedHilbert completedHilbert}
    (h : Installed c s visible first stage K near T C B V) (hB : 0 < B)
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    V v = v ∧ V.symm v = v := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := h
  let time := -1 / c.hbar
  let E := (base c).F.energy
  let J := rareReturn_outerDyadicBoundaryWindow B
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have soft {A : Set ℝ} (hA : MeasurableSet A) :
      OccupiedSoftColumn (x := base c) c completedSectors t (E.P A v) :=
    OccupiedSoftColumn.energyProjection (x := base c) completedSectors rfl hA hv
  refine rareReturn_outgoing_outer_dyadic_fixes_of_kernels (x := base c) hB
    (fun j => (D.slab j).generator) U hU X (fun j => (D.full j).flow time)
    (fun j => D.diagonal j (-time)) hGraph hOff hOn time v ?_ ?_ ?_
  · exact fun j => (D.slab j).soft_kernel (hI j) (soft (hI j))
  · exact fun j => (rareReturn_outer_stone_fixes_kernel (D.full j).stone
      ((D.full j).soft_kernel (hJ j) (soft (hJ j))) time).1
  · intro j
    let w := E.P (J j) v
    have hLeft := (rareReturn_outer_stone_fixes_kernel (D.left j).stone
      ((D.left j).soft_kernel ((hJ j).inter (hI j)) (soft (hJ j))) (-time)).1
    have hRight := (rareReturn_outer_stone_fixes_kernel (D.right j).stone
      ((D.right j).soft_kernel ((hJ j).inter (hI (j + 1))) (soft (hJ j))) (-time)).1
    change (D.right j).flow (-time) ((D.left j).flow (-time) w) = w
    rw [hLeft, hRight]

variable {K' A' : Bool → ℕ → ℕ → Op completedHilbert}
    {T' : Bool → ℕ → Op completedHilbert} {U : Unitary completedHilbert completedHilbert}

/-- Both closed colours fix the same ultrasoft column at the installed
slab and boundary times. The inverse of their ordered product fixes it as well. -/
theorem Ordered.ultrasoft
    (h : Ordered c s visible first stage K' near T' C B U) (hB : 0 < B)
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    U v = v ∧ U.symm v = v := by
  obtain ⟨U₀, U₁, rfl, h₀, h₁⟩ := h
  have hFix : (U₀.trans U₁) v = v :=
    (congrArg U₁ (h₀.soft_fixes hB hv).1).trans (h₁.soft_fixes hB hv).1
  exact ⟨hFix, (U₀.trans U₁).symm_apply_eq.mpr hFix.symm⟩

/-- Apply the ultrasoft identity to the colour pair installed from the
actual rows of either field. -/
theorem FromRows.ultrasoft
    (h : FromRows c s visible first stage K' A' near T' C B U) (hB : 0 < B)
    (hv : OccupiedSoftColumn (x := base c) c completedSectors t v) :
    U v = v ∧ U.symm v = v :=
  h.ordered.ultrasoft hB hv

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
