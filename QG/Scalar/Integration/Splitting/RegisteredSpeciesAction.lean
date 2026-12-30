import QG.Scalar.Integration.Splitting.RegisteredSpeciesInstallation
import QG.Scalar.Integration.Splitting.RegisteredSpeciesSpectators
import QG.Scalar.Integration.RegisteredPairMotion
import QG.Scalar.Integration.Splitting.RegisteredScalarMotion

/-! The physical symmetry of the conversion follows from the tensor
profile on two active legs and the chosen position test. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSpeciesBlocks

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness RegisteredSplitting
open RegisteredSpeciesCompression RegisteredSpeciesMotion
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The dyadic cuts, scalar columns, Bose screening and all spectators
are the same in the group law and both graph estimates. -/
theorem install_of_pair (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (B : ℝ) (first : ℕ)
    (hB : B ∈ Ioo 0 (c.mass * r first / 4))
    (self : ∀ j, IsSelfAdjoint (L j))
    (pos : ∀ j ≥ first, ∀ M : RadialMotion, Function.Commute (L j) (M.act (base c)))
    (tensor : ∀ (M : RadialMotion) j, TransferMotion M c (D j)) :
    ∃ R : FactorMap (elementaryBoundary c), Installed D c s stage ha L B first R.map ∧
      OuterBands c B 3 R.map ∧ JointOrders (base c).F R.map :=
  install D c s stage ha L B first hB self pos (fun j _ M =>
    RegisteredSpeciesSpectators.signed_hamiltonian_of_active_transfers D c ha (r j) M
      (stagePairTransfer_motion D c a _ M (tensor M))
      (RegisteredScalarMotion.stageModeTransfer_motion M c ha _))

end QG.Scalar.Integration.RegisteredSpeciesBlocks
