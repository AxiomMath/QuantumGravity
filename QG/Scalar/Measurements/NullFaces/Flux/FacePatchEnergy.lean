import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergy
import QG.Scalar.Measurements.NullFaces.Flux.FaceDominance
import QG.Scalar.Measurements.NullFaces.Operators.ClosedPatch

open QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Species Disk supportedPotential energyDomain)

namespace QG.Scalar.Laboratory

theorem patchCommutation_of_supported_angular_reads
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}
    (w : Field x) (V : Inverse Barriers.modes D positive C) (S : History → Tangent) :
    PatchCommutation w V S := by
  apply patchCommutation_of_angular_parseval w V S
  · intro I O a _ hcl ha
    exact angularRead_energyDomain_supportedPotential D positive hcl ha
  · intro I O a _ hcl ha j t ht
    exact ⟨(potentialMode_hasDerivAt ha j t).differentiableAt,
      angularMultiplier_differentiableAt D j (hcl (subset_closure ht))⟩
  · intro I O O' a a' _ hcl ha ha'
    exact angularFluxParseval_supportedPotential D hcl ha ha'

end QG.Scalar.Laboratory
