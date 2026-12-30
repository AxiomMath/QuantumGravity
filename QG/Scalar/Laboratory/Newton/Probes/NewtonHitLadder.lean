import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
import QG.Boson.Free

/-! The physical one-leg ladder with a total input count ceiling.
The adjoint has the same ceiling on the output. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false

/-- The common total count cut on the completed Fock space. -/
def newtonHitQ (n : ℕ) : Op completedHilbert :=
  (ShellObservable.number.spectral completedSectors).P (Iic (n:ℝ))

/-- The annihilator through total input count n. -/
def newtonHitLower (n : ℕ) {f : Amp} (hf : Amplitude f) : Op completedHilbert :=
  ∑ k ∈ Finset.range n, relativeEntry_countAnnihilation completedSectors k
    (relativeEntry_countProbe_memLp hf 0)

end QG.Scalar.Laboratory
