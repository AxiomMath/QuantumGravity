import QG.Scalar.Measurements.Area.Focusing.MovingRadiusAtFace
import QG.Scalar.Measurements.NullFaces.Flux.FacePatchEnergy

open QG.ScalarModel QG.Canonical.Null QG.Canonical.Stations

namespace QG.Scalar.Laboratory

/-- Closed-patch commutation and moving-radius transport hold for the
canonical harmonics on either face with its supplied Ward inverse. -/
theorem atFace_of_equivalence {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b C : ℝ} {z : Label} {D : Diamond e b z}
    {positive : Bool} (w : Field x) (V : Inverse Barriers.modes D positive C)
    (S : History → Tangent) (hEquivalence : Equivalence w V S) :
    AtFace w S V :=
  ⟨hEquivalence, patchCommutation_of_supported_angular_reads w V S,
    fun _ hK hKD => diamond_movingRadius D hK hKD⟩

end QG.Scalar.Laboratory
