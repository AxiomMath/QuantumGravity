import QG.Witness.InverseTests
import QG.Witness.Relative

/-! The same scalar measurement on the elementary and the prescribed
cut. Its target uses the completed Fock resolvent at the specified
relative map. The finite words enter only through upper bounds. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Witness
open ScalarModel Construction Cutoffs Boson

variable {c : Constants} {m : Identification completedHilbert}

abbrev freeMap : Unitary completedHilbert completedHilbert :=
  LinearIsometryEquiv.refl ℂ _

def fockEntry (c : Constants) (B : Unitary completedHilbert completedHilbert) (u v : Label) : ℂ :=
  ⟪B (cutVector c u),inverseEnergy (fock c.hbar).energy (B (cutVector c v))⟫_ℂ

theorem freeEntry (c : Constants) (u v : Label) :
    inversePair (Boson.continuum c).D u v = fockEntry c freeMap u v := rfl

theorem MapLaws.cutEntry (h : MapLaws (elementaryBoundary c) m) (u v : Label) :
    inversePair h.onCut.dynamics u v = fockEntry c (m.field.trans m.spectral) u v := by
  let B := m.field.trans m.spectral
  have ht := MapLaws.energyTransport (b := elementaryBoundary c) (MapLaws.cutMaps m)
  change ⟪cutVector c u,inverseEnergy h.onCut.dynamics.energy (cutVector c v)⟫_ℂ = _
  refine (B.inner_map_map (cutVector c u)
    (inverseEnergy h.onCut.dynamics.energy (cutVector c v))).symm.trans ?_
  have he := Spectral.transportBounded ht (Recognition.inverseBB continuous_id) (cutVector c v)
  exact congrArg (inner ℂ (B (cutVector c u))) he

end QG.Witness
