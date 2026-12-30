import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation
import QG.Scalar.Integration.Splitting.RegisteredSpeciesDecay
import QG.Scalar.Integration.Splitting.RegisteredSpeciesField
import QG.Scalar.Integration.Splitting.RegisteredDyadicField

/-! The free limit and the two field actions of the installed species factor. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Scattering RegisteredSplitting
open Canonical.CellFrame (decaysOnFree)
open RegisteredSpeciesCompression RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph
open private exponentialGroup_stone_graph exponentialGroup_reduces_of_compression from
  QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

local instance {H : Hilbert} : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ _

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

private theorem Installed.readback (h : Installed D c s stage ha L B first V)
    (hB : 0 < B) (self : ∀ j, IsSelfAdjoint (L j)) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let I := rareReturn_outerDyadicSlab B
    let J := rareReturn_outerDyadicBoundaryWindow B
    let t := -1 / c.hbar
    let A j := (exponentialGroup (Kslab D c s stage ha L B first j)
      (slab_laws D c s stage ha L B first self hB j).1).U t
    let F j := (exponentialGroup (Kfull D c s stage ha L B first j)
      (full_laws D c s stage ha L B first self hB j).1).U t
    let P j := (exponentialGroup (Kdiag D c s stage ha L B first j)
      (diag_laws D c s stage ha L B first self hB j).1).U (-t)
    let W j := (F j).trans (P j)
    ∃ (U C : Unitary completedHilbert completedHilbert), V = C.trans U ∧
      (∀ j v, U (E.P (I j) v) = A j (E.P (I j) v)) ∧
      (∀ v, C (E.P (⋃ j, J j)ᶜ v) = E.P (⋃ j, J j)ᶜ v) ∧
      (∀ j v, C (E.P (J j) v) = W j (E.P (J j) v)) ∧
      (∀ j v, E.P (I j) (A j v) = A j (E.P (I j) v)) ∧
      ∀ j v, E.P (J j) (W j v) = W j (E.P (J j) v) := by
  intro E I J t A F P W
  obtain ⟨G, U, C, hU, hV, hGraph, hOff, hOn⟩ := h
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hSlab := slab_laws D c s stage ha L B first self hB
  have hFull := full_laws D c s stage ha L B first self hB
  have hDiag := diag_laws D c s stage ha L B first self hB
  have hReduceS (j : ℕ) := exponentialGroup_reduces_of_compression E (hI j)
    (hSlab j).1 (hSlab j).2.1
  refine ⟨U t, C, hV, ?_, hOff, hOn, fun j => hReduceS j t, ?_⟩
  · intro j
    obtain ⟨Z, hZ, hZGraph⟩ := exponentialGroup_stone_graph _ (hSlab j).1
    exact outerDyadic_slab_apply_of_graph hZ hU (E.P (I j))
      (outer_projection_of_subset E (hI j) (hI j) Subset.rfl) (hReduceS j)
      (fun v w hv => (hGraph j v w hv).trans (hZGraph v w).symm) t
  · intro j v
    have hReduceF := exponentialGroup_reduces_of_compression E (hJ j) (hFull j).1 (hFull j).2.1 t
    have hReduceD := exponentialGroup_reduces_of_compression E (hJ j) (hDiag j).1 (hDiag j).2.1 (-t)
    have hDiagStep : E.P (J j) (P j (F j v)) = P j (E.P (J j) (F j v)) := hReduceD _
    exact hDiagStep.trans (congrArg (P j) (hReduceF v))

private theorem exponentialGroup_op {H : Hilbert} (K : Op H) (self : IsSelfAdjoint K) (t : ℝ) :
    unitaryOp ((exponentialGroup K self).U t) = exp (t • (Complex.I • K)) :=
  ContinuousLinearMap.ext (exponentialGroup_apply K self t)

private theorem exponentialGroup_free {x : Realized c} {K : Op x.H}
    (self : IsSelfAdjoint K) (hK : decaysOnFree x K) (t : ℝ) :
    decaysOnFree x (unitaryOp ((exponentialGroup K self).U t) - 1) := by
  rw [exponentialGroup_op]
  exact decaysOnFree_exp hK t

private theorem exponentialGroup_fieldPair {x : Realized c} {out : Bool} {K : Op x.H}
    (self : IsSelfAdjoint K)
    (hK : FieldAction out (fieldFamilies x) (fieldFamilies x) K) (t : ℝ) :
    FieldPair x out ((exponentialGroup K self).U t) := by
  let G := exponentialGroup K self
  have hInv : (G.U t).symm = G.U (-t) := by
    apply LinearIsometryEquiv.ext
    intro v
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (G.neg_apply t ((G.U t).symm v)).symm
  change FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U t)) ∧
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (G.U t).symm)
  rw [hInv, exponentialGroup_op, exponentialGroup_op]
  exact ⟨field_action_exp hK t, field_action_exp hK (-t)⟩

/-- The displacement from the identity of the installed species factor
decays at both free ends when the local position tests do. -/
theorem Installed.free (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (self : ∀ j, IsSelfAdjoint (L j))
    (hL : ∀ j ≥ first, decaysOnFree (base c) (L j)) :
    decaysOnFree (base c) (unitaryOp V - (1 : Op completedHilbert)) := by
  obtain ⟨U, C, rfl, hSlab, hOff, hOn, _, _⟩ := h.readback hB self
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (j : ℕ) :=
    decay_free D c s stage ha L hA first (last c B first j) hL
  refine outerDyadic_free (base c) hB U C _ _ hSlab hOff hOn ?_ ?_
  · intro j
    exact exponentialGroup_free (x := base c) (slab_laws D c s stage ha L B first self hB j).1
      (hCompress (hI j) j) t
  · intro j
    have hDiag : decaysOnFree (base c) (Kdiag D c s stage ha L B first j) := by
      intro out v
      have hLeft := hCompress ((hJ j).inter (hI j)) j out v
      have hRight := hCompress ((hJ j).inter (hI (j + 1))) j out v
      have hSum := hLeft.add hRight
      rw [add_zero] at hSum
      exact hSum.congr fun _ => rfl
    exact decaysOnFree_trans (x := base c)
      (exponentialGroup_free (x := base c) (full_laws D c s stage ha L B first self hB j).1
        (hCompress (hJ j) j) t)
      (exponentialGroup_free (x := base c) (diag_laws D c s stage ha L B first self hB j).1 hDiag (-t))

/-- The installed species factor and its inverse act on the signed field
families from the position and conversion-generator actions. -/
theorem Installed.fieldPair (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (self : ∀ j, IsSelfAdjoint (L j)) (out : Bool)
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (L j))
    (hGen : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c))
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    FieldPair (base c) out V := by
  obtain ⟨U, C, rfl, hSlab, hOff, hOn, hReduceS, hReduceW⟩ := h.readback hB self
  let t := -1 / c.hbar
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  have hCompress {A : Set ℝ} (hA : MeasurableSet A) (j : ℕ) :=
    compression_action D c s stage ha L hA first (last c B first j) out hPos hGen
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
