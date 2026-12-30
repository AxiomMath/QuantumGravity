import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl
import QG.Scalar.Measurements.NullFaces.Flux.PatchLocality
import QG.Scalar.Measurements.NullFaces.Flux.PatchProfile

open QG.ScalarModel QG.Canonical.Null
open QG.ScalarModel.Null (Species Harmonics Disk supportedPotential energyDomain)

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} {positive : Bool}

/-- Assemble canonical patch commutation from the smooth annular
admission, affine differentiability, and the angular Parseval identity. -/
theorem patchCommutation_of_angular_parseval (w : Field x) (V : Inverse H D positive C) (S : History → Tangent)
    (hEnergy : ∀ (I : Set ℝ) (O : Disk) (a : Species → Function4), IsOpen I →
      closure I ⊆ Set.Ioo 0 D.B → supportedPotential I O a →
      energyDomain positive D.B (angularRead H D a))
    (hDiff : ∀ (I : Set ℝ) (O : Disk) (a : Species → Function4), IsOpen I →
      closure I ⊆ Set.Ioo 0 D.B → supportedPotential I O a → ∀ j, ∀ t ∈ I,
      DifferentiableAt ℝ (potentialMode H a j) t ∧ DifferentiableAt ℝ (angularMultiplier D j) t)
    (hParseval : ∀ (I : Set ℝ) (O O' : Disk) (a a' : Species → Function4), IsOpen I →
      closure I ⊆ Set.Ioo 0 D.B → supportedPotential I O a → supportedPotential I O' a' →
      AngularFluxParseval H D a a') :
    PatchCommutation w V S := by
  apply patchCommutation_of_smooth_flux w V S hEnergy
    (fun _ _ hU hW => completed_sub_profiles hU hW)
  intro I O O' a a' hI hcl hdisj ha ha'
  exact smooth_patch_flux_of_parseval H D ha ha' hdisj
    (fun j t ht => ⟨(hDiff I O a hI hcl ha j t ht).1,
      (hDiff I O' a' hI hcl ha' j t ht).1, (hDiff I O a hI hcl ha j t ht).2⟩)
    (hParseval I O O' a a' hI hcl ha ha')

end QG.Scalar.Laboratory
