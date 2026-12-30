import QG.Scalar.Integration.Placement.RegisteredOccupiedClasses
import QG.Scalar.Integration.Placement.RegisteredOccupiedExponential
import QG.Scalar.Integration.Splitting.RegisteredEnergyExponential
import QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

/-! The three anchor sums, the slow slab and the two slow boundary
sums all act on the occupied carrier of the selected fitted region. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Fields Scattering
open Canonical.RadialDelay (Windows)
open Canonical.CellFrame (decaysOnFree)
open Scattering.RadialRegistration (base)
open BoundedInteraction.Group (exponentialGroup)
open private exponentialGroup_reduces_of_compression from QG.Scalar.Integration.Splitting.RegisteredBoundedDyadic
open private projected_pieces_commute from QG.Scalar.Integration.Splitting.RegisteredDyadicMotion
open private exp_signed_motion from QG.Scalar.Integration.Splitting.RegisteredRowMotion
open private fieldPair_patch from QG.Scalar.Integration.Splitting.RegisteredDyadicField
open private exponentialGroup_fieldPair exponentialGroup_free from QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

/-- Laboratory interval and occupied-carrier support on the same generator.
The motion equation includes the imaginary unit for the real symmetry. -/
structure OccupiedBlock (c : Constants) (W : Windows) (Ec : ℝ) (I : Set ℝ)
    (K : Op completedHilbert) : Prop where
  self : IsSelfAdjoint K
  window : let Q : Op completedHilbert := (base c).F.energy.P I
           Q * K * Q = K
  carrier : let P := occupiedProjection c W Ec
            P * K * P = K
  motion : ∀ M : RadialMotion, Function.Commute (Complex.I • K : Op completedHilbert)
    (M.act (base c))

/-- The literal direct sum, extended by identity on the unused energies. -/
structure OccupiedSum (c : Constants) (W : Windows) (Ec : ℝ) (J : ℕ → Set ℝ)
    (K : ℕ → Op completedHilbert) (t : ℝ) (U : Unitary completedHilbert completedHilbert) :
    Prop where
  measurable : ∀ j, MeasurableSet (J j)
  apart : Pairwise fun i j => Disjoint (J i) (J j)
  row : ∀ j, OccupiedBlock c W Ec (J j) (K j)
  off : ∀ v, U ((base c).F.energy.P (⋃ j, J j)ᶜ v) = (base c).F.energy.P (⋃ j, J j)ᶜ v
  on : ∀ j v, U ((base c).F.energy.P (J j) v) =
    (exponentialGroup (K j) (row j).self).U t ((base c).F.energy.P (J j) v)

variable {c : Constants} {W : Windows} {Ec t : ℝ} {J : ℕ → Set ℝ} {K : ℕ → Op completedHilbert}
    {U : Unitary completedHilbert completedHilbert}

theorem exists_occupiedSum (hJ : ∀ j, MeasurableSet (J j))
    (hd : Pairwise fun i j => Disjoint (J i) (J j))
    (hK : ∀ j, OccupiedBlock c W Ec (J j) (K j)) (t : ℝ) :
    ∃ U, OccupiedSum c W Ec J K t U := by
  obtain ⟨U, ho, hi⟩ := exists_energy_exponential (base c).F.energy J hJ hd K
    (fun j => (hK j).self) (fun j => (hK j).window) t
  exact ⟨U, hJ, hd, hK, ho, hi⟩

namespace OccupiedSum

variable (h : OccupiedSum c W Ec J K t U)

set_option quotPrecheck false in
local notation "X" => (fun j => (exponentialGroup (K j) (h.row j).self).U t)

include h

private theorem local_reduces (j : ℕ) (v : completedHilbert.E) :
    (base c).F.energy.P (J j) (X j v) = X j ((base c).F.energy.P (J j) v) :=
  exponentialGroup_reduces_of_compression (base c).F.energy (h.measurable j) (h.row j).self (h.row j).window t v

theorem reduces (j : ℕ) (v : completedHilbert.E) :
    (base c).F.energy.P (J j) (U v) = U ((base c).F.energy.P (J j) v) :=
  unitary_reduces_energy_partition (base c).F.energy J h.measurable h.apart U X h.off h.on h.local_reduces j v

theorem sandwich :
    let P := occupiedProjection c W Ec
    ∀ v, U v - v = P (U (P v) - P v) :=
  occupiedProjection_sandwich_partition c W Ec J h.measurable h.apart U X h.off h.on
    (fun j => occupiedProjection_sandwich_exp c W Ec _ (h.row j).self (h.row j).carrier t)

theorem motion (M : RadialMotion) : Function.Commute U (M.act (base c)) := by
  let R : completedHilbert.E ≃ₗᵢ[ℝ] completedHilbert.E := M.realAction (base c)
  have hR : (R : completedHilbert.E → completedHilbert.E) = M.act (base c) :=
    funext (M.realAction_apply (base c))
  rw [← hR]
  let E : Spectrum completedHilbert := (base c).F.energy
  refine projected_pieces_commute E J h.measurable h.apart U R ?_
    (fun j => ⇑(X j)) ?_ h.on h.off
  · intro A hA
    rw [hR]
    exact M.energy_commute (x := base c) hA
  · intro j
    rw [hR]
    exact exp_signed_motion M (K j) ((h.row j).motion M) t

theorem free (hK : ∀ j, decaysOnFree (base c) (K j)) :
    decaysOnFree (base c) (unitaryOp (H := (base c).H) U - 1) :=
  decaysOnFree_patch (base c) J h.measurable h.apart U X h.on h.off
    (fun j => exponentialGroup_free (x := base c) (h.row j).self (hK j) t)

theorem fieldPair (out : Bool)
    (hK : ∀ j, FieldAction out (fieldFamilies (base c)) (fieldFamilies (base c)) (K j)) :
    FieldPair (base c) out U :=
  fieldPair_patch (base c) J h.measurable h.apart U X h.on h.off h.local_reduces out
    (fun j => exponentialGroup_fieldPair (x := base c) (h.row j).self (hK j) t)

end OccupiedSum
end QG.Scalar.Integration.RegisteredSplitting
