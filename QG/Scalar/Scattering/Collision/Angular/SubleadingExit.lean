import QG.Scalar.Scattering.Collision.Angular.SubleadingGeneratorElastic

/-! The nonelastic action on scalar angular incident vectors. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

namespace SmoothMixedCollision

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The actual scalar incident action with its elastic scalar component removed. -/
def subleadingExit {ξ : ℝ} (hξ : 0 < ξ) :
    Lp ℂ 2 phaseTwo →L[ℂ] AnnularFrame.UnitRestCoefficient :=
  D.subleadingGenerator (physicalRestCentre c ⟨ξ,hξ⟩) -
    subleadingInjection.comp ((subleadingElasticFibre c A hξ).operator phaseTwo)

end SmoothMixedCollision
end QG.Scalar.Scattering
