import QG.Scalar.Integration.Splitting.RegisteredGroupConversion
import QG.Scalar.Integration.Splitting.RegisteredGroupHamiltonian
import QG.Scalar.Integration.Splitting.RegisteredGroupSpecies
import QG.Scalar.Integration.Splitting.RegisteredGroupRemoval
import QG.Scalar.Integration.RegisteredPairMotion
import QG.Scalar.Integration.Splitting.RegisteredScalarMotion

/-! The two physical conversions and their inverse actions on the
selected factor. Spatial covariance on the input tensor dyads suffices
for the labelled phase comparison at every window. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Scattering
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (decaysOnFree)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- The actual scalar wave and cut tensor pair give the signed
field action on both ends. No phase test on the Hamiltonian is needed. -/
theorem groupHamiltonian (x : Realized c) (D : PairDyads) {a : ℝ}
    (ha : 0 < a) (B : ℝ) (out : Bool)
    (tensor : ∀ y j, TransferMotion (.spatial y) c (D j)) :
    FieldAction out (fieldFamilies x) (groupFamilies x) (stageFockHamiltonian D c x.F ha B) := by
  apply groupHamiltonian_of_rows x D ha B out
  · intro n
    exact groupConversion_pair x (stagePairTransfer D c a B) (pairSpectatorTransfer D c a B n)
      (fun y => stagePairTransfer_motion D c a B (.spatial y) (tensor y))
      (pairSpectatorTransfer_read D c a B n) out
  · intro n
    exact groupConversion_pair x (ScalarConversion.stageModeTransfer c ha B)
      (ScalarConversion.stageSpectatorTransfer c ha B n)
      (fun y => RegisteredScalarMotion.stageModeTransfer_motion (.spatial y) c ha B)
      (ScalarConversion.stageSpectatorTransfer_read c ha B n) out

/-- The position compression removes a possible free output of a
merge on either side of each slab, including the boundary correction. -/
theorem species_group_field {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ} {ha : 0 < a}
    {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}
    (h : RegisteredSpeciesBlocks.Installed D c s stage ha L B first V)
    (hB : 0 < B) (tensor : ∀ y j, TransferMotion (.spatial y) c (D j))
    (self : ∀ j, IsSelfAdjoint (L j)) (out : Bool)
    (hPos : ∀ j ≥ first, FieldAction out (fieldFamilies (base c)) (groupFamilies (base c)) (L j))
    (hFree : ∀ j ≥ first, decaysOnFree (base c) (L j)) :
    FieldPair (base c) out V :=
  h.fieldPair_of_groups hB self out
    (fun j hj => group_decay_field (hPos j hj) (self j) (hFree j hj)) hFree
    (fun j _ => groupHamiltonian (base c) D ha (r j) out tensor)

end QG.Scalar.Integration.RegisteredSplitting
