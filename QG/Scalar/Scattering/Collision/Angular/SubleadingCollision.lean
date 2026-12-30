import QG.Scalar.Scattering.Collision.Angular.SubleadingSlotGram
import QG.Scalar.Scattering.Collision.Angular.SubleadingTotalExit
import QG.Scalar.Scattering.Collision.Angular.SubleadingResidualPrice

/-! The rest-frame scalar amplitude on the installed full generator. -/

noncomputable section
namespace QG.Scalar.Scattering.SmoothMixedCollision
open ScalarModel

variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)
  {x : Realized c} {p : Packets x}

/-- One angular kernel for all disjoint even test pairs at each positive
mass, with the compact-uniform subleading term on the open transfer interval. -/
theorem subleading (h : FullCollisionCoreBounds p (adjusted A D.adjustment))
    (g : GeneratorLaw p (adjusted A D.adjustment) true) :
    Subleading p (adjusted A D.adjustment) :=
  D.subleading_of_exitBounds h g
    (D.subleadingExitBounds (D.subleadingSlotBounds_of_gram D.subleadingSlotGram))

end QG.Scalar.Scattering.SmoothMixedCollision
