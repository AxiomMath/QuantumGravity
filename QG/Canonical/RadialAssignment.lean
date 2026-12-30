import QG.Canonical.Scattering
import QG.Canonical.RadialProduct
import QG.Canonical.ExtraRotation

/-! Volume II · Use the selected Theorem 5 measurements, signed kernels, packet
disintegration and the whole off-energy product together at the common assignment. -/

namespace QG.Canonical.RadialAssignment
open ScalarModel

variable {c : Constants} {x : Realized c}

def Selected (w : Field x) (f : Factors x) : Prop :=
  Recoil c ∧ PoleCorrelation w ∧ Cluster x ∧
  ∃ (A : CollisionData) (p : Packets x) (z : Residues p f w) (m : Ends z),
    GeneratorLaw p A true ∧ Ceilings p A ∧ WindowSeparation A c ∧ DeflectionLaw p A ∧
    MixedEscape p ∧ Subleading p A ∧ CompleteWaves p f ∧ FieldWaves m ∧
    HardEstimates m ∧ FiveLegs m ∧ FiveProbability m ∧ SoftColumns m ∧ BookPair c A ∧
    Nonempty (RadialProduct.Data p A f)

theorem Selected.original {w : Field x} {f : Factors x} (h : Selected w f) :
    Scattering w f := by
  obtain ⟨r, pole, cl, A, p, z, m, gen, ceil, sep, defl, escape, sub, complete,
    field, hard, fast, prob, soft, pair, _⟩ := h
  exact ⟨r, pole, cl, A, p, z, m, gen, ceil, sep, defl, escape, sub, complete,
    field, hard, fast, prob, soft, pair⟩

end QG.Canonical.RadialAssignment
