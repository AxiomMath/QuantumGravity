import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

/-! Signed field action of the installed species factor with group-valued local conversions. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering RegisteredSplitting
open Canonical.CellFrame (decaysOnFree)
open RegisteredSpeciesCompression RegisteredSpeciesConversion
open RegisteredConversionWindow (narrow_borel wide_borel)
open Scattering.RadialRegistration (base)
open private Installed.readback exponentialGroup_fieldPair from QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

private theorem position_action_of_groups {x : Realized c} {out : Bool} {T : Op x.H}
    (hT : FieldAction out (fieldFamilies x) (fieldFamilies x) T) (hFree : decaysOnFree x T) :
    FieldAction out (groupFamilies x) (fieldFamilies x) T := by
  intro u hu
  obtain ⟨f, hf, v, rfl⟩ := groupFamilies_mem.mp hu
  simp only [map_add]
  exact (fieldClose out (fieldFamilies x)).add_mem (hT f hf)
    (fieldClose_zero (fieldFamilies x) (hFree out v))

private theorem compression_action_of_groups {A : Set ℝ} (hA : MeasurableSet A) (stop : ℕ)
    (out : Bool)
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (L j))
    (hFree : ∀ j ≥ first, decaysOnFree (base c) (L j))
    (hGen : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (compression D c s stage ha L A first stop) := by
  have hP := fieldFamilies_energy (base c) hA out
  have hRows := FieldAction.sum (Finset.Ico first stop) (speciesRow D c s stage ha L)
    (out := out) (P := fieldFamilies (base c)) (Q := fieldFamilies (base c)) (fun j hj => by
      have hFirst := (Finset.mem_Ico.mp hj).1
      have hL := hPos j hFirst
      have hLGroup := position_action_of_groups hL (hFree j hFirst)
      have hK := hGen j hFirst
      have hGate := gate_action c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ)) out
      have hSandwich := (((hGate.comp hLGroup).comp hK).mul hL).mul hGate
      have hNarrow := energy_bounded_action c (bbMul (narrow_borel c s j) (narrow_borel c s j)) out
      have hWide := energy_bounded_action c (wide_borel c j) out
      exact (((hNarrow.mul hSandwich).mul hWide).add ((hWide.mul hSandwich).mul hNarrow)).smul (1 / 2))
  exact (hP.mul hRows).mul hP

/-- The installed species factor and its inverse preserve the signed field
closure because the left position test sends the free component to zero at that end. -/
theorem Installed.fieldPair_of_groups (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (self : ∀ j, IsSelfAdjoint (L j)) (out : Bool)
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (L j))
    (hFree : ∀ j ≥ first, decaysOnFree (base c) (L j))
    (hGen : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    FieldPair (base c) out V := by
  obtain ⟨U, C, rfl, hSlab, hOff, hOn, hReduceS, hReduceW⟩ := Installed.readback h hB self
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (j : ℕ) :=
    compression_action_of_groups (s := s) (stage := stage) hA (last c B first j) out hPos hFree hGen
  refine outerDyadic_field (base c) hB U C _ _ hSlab hOff hOn hReduceS hReduceW out ?_ ?_
  · intro j
    exact exponentialGroup_fieldPair (x := base c) (slab_laws D c s stage ha L B first self hB j).1
      (hCompress (hI j) j) t
  · intro j
    exact (exponentialGroup_fieldPair (x := base c) (full_laws D c s stage ha L B first self hB j).1
      (hCompress (hJ j) j) t).trans
      (exponentialGroup_fieldPair (x := base c) (diag_laws D c s stage ha L B first self hB j).1
        ((hCompress ((hJ j).inter (hI j)) j).add (hCompress ((hJ j).inter (hI (j + 1))) j)) (-t))


end QG.Scalar.Integration.RegisteredSpeciesBlocks
