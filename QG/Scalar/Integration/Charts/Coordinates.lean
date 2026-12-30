import QG.Scalar.Integration.Charts.End
import QG.Scalar.Integration.Charts.Proper
import QG.Scalar.Integration.Operations.Reach
import QG.Scalar.Integration.Charts.InverseSection
import QG.Scalar.Geometry.Normalization.Prior
import QG.Scalar.Geometry.Flow.Sections
import QG.Witness.Split

/-! Transport and chart qualifications of the actual canonical background. -/

noncomputable section

namespace QG.Scalar.Integration
open ScalarModel

theorem compatibleOfTransitions {c : Constants} (x : Realized c)
    (h : x.θ.classical.transitions = {A | Transport.overlap A}) :
    Canonical.Admission.compatible x :=
  ⟨globalConsistency x.H, transportReached x.H, Witness.independent x.H,
    endAction x, (Geometry.transportSections_iff x).mpr h, Geometry.properFlow x⟩

theorem coordinatesOfOverlaps {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent}
    (h : x.θ.classical.transitions = {A | Transport.overlap A})
    (he : Canonical.Linearizes e S) :
    Canonical.Section.OnSections e S ↔ ∀ A : SectionChange, Transport.overlap A →
      InverseVariation A := by
  have ht := (Geometry.transportSections_iff x).mpr h
  constructor
  · intro hs A hA
    exact (overlap_presents_iff hA).mp (hs.transitions A ((ht.1 A).mpr hA))
  · intro hi
    exact sections_of_all_overlaps ht hi he

theorem coordinateFields {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {S : History → Tangent}
    (h : x.θ.classical.transitions = {A | Transport.overlap A})
    (he : Canonical.Linearizes e S) :
    Canonical.Admission.compatible x ∧ Transport.passive x ∧
      Canonical.Section.OnSections e S ∧ Canonical.ProperChange.Transport e ∧
      Transport.priorInvariant :=
  ⟨compatibleOfTransitions x h, Geometry.passiveSections x,
    (coordinatesOfOverlaps h he).mpr (fun _ => inverseVariation_of_overlap), properTransport e, Geometry.finitePlanePriorInvariant⟩

end QG.Scalar.Integration
