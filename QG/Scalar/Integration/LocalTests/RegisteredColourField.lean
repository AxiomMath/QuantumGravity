import QG.Scalar.Integration.LocalTests.RegisteredColourInstallation
import QG.Scalar.Integration.Splitting.RegisteredDyadicField
import QG.Scalar.Integration.Splitting.RegisteredFieldGuards

/-! The signed field action of the local terms passes to the
unbounded interval group by count approximation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Scattering.RadialRegistration (base)
open RegisteredConversionWindow (narrow_borel wide_borel)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- Only local operators on the active rows enter the field action.
The difference is read between its two original middle guards. -/
structure FieldRows (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (K : ℕ → ℕ → Op completedHilbert) (near T : ℕ → Op completedHilbert) (out : Bool) : Prop where
  hidden : ∀ j ≥ visible, ∀ n, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K n j)
  position : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (near j)
  subtracted : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
    (difference c visible stage T j)

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
variable {A : Set ℝ} {C : ℝ} {out : Bool}

theorem FieldRows.matrix_action (h : FieldRows c visible first stage K near T out)
    (s : Schedule) (hA : MeasurableSet A) (d : ℝ) (n : ℕ) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (matrix c s visible first stage K near T A d n) := by
  have hP := fieldFamilies_energy (base c) hA out
  have hV : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (visibleSum c visible stage K (commonIndices c visible d) n) := by
    unfold visibleSum
    refine FieldAction.sum _ _ fun j hj => ?_
    have hD := visible_action c visible j stage out
    exact (hD.mul (h.hidden j (Finset.mem_Ico.mp hj).1 n)).mul hD
  have hS : FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (∑ j ∈ subtractedIndices c first d, polarized c s j (interior c visible stage near T j)) := by
    refine FieldAction.sum _ _ fun j hj => ?_
    have hFirst := (Finset.mem_Ico.mp hj).1
    have hGuard := subtraction_action c visible (r j) ((stage j : ℝ)^(-(3 / 4) : ℝ)) out
    have hL := h.position j hFirst
    have hInterior := (((hGuard.mul hL).mul (h.subtracted j hFirst)).mul hL).mul hGuard
    have hN := energy_bounded_action c (bbMul (narrow_borel c s j) (narrow_borel c s j)) out
    have hW := energy_bounded_action c (wide_borel c j) out
    exact (((hN.mul hInterior).mul hW).add ((hW.mul hInterior).mul hN)).smul (1 / 2)
  exact (hP.mul (hV.add hS)).mul hP

theorem Interval.action (g : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (h : FieldRows c visible first stage K near T out) (t : ℝ) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (unitaryOp (g.flow t)) := by
  obtain ⟨d, _, hd⟩ := g.cutoffs
  exact hd.action (h.matrix_action s hA d) t

theorem Interval.fieldPair (g : Interval c s visible first stage K near T C A)
    (hA : MeasurableSet A) (h : FieldRows c visible first stage K near T out) (t : ℝ) :
    FieldPair (base c) out (g.flow t) := by
  refine ⟨g.action hA h t, ?_⟩
  have hInv := g.action hA h (-t)
  rw [← g.inverse] at hInv
  exact hInv

/-- Both signed actions at the actual slab and corrected boundary
product, with the reversed boundary order for the adjoint. -/
theorem Installed.fieldPair {B : ℝ} {V : Unitary completedHilbert completedHilbert}
    (hV : Installed c s visible first stage K near T C B V) (hB : 0 < B)
    (h : FieldRows c visible first stage K near T out) : FieldPair (base c) out V := by
  obtain ⟨D, G, U, X, hU, rfl, hGraph, hOff, hOn⟩ := hV
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine outerDyadic_field (base c) hB (U t) X (fun j => (D.slab j).flow t)
    (fun j => D.boundary j t) (D.slab_apply hB hU hGraph t) hOff hOn
    (fun j => ((D.slab j).support (hI j)).2 t) (fun j => D.boundary_reduce hB j t) out
    (fun j => (D.slab j).fieldPair (hI j) h t) ?_
  intro j
  exact ((D.full j).fieldPair (hJ j) h t).trans
    (((D.left j).fieldPair ((hJ j).inter (hI j)) h (-t)).trans
      ((D.right j).fieldPair ((hJ j).inter (hI (j+1))) h (-t)))

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
