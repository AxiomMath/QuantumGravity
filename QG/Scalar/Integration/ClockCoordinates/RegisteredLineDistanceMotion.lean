import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceRotation
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineDistanceSpatial

/-! Radial motion of the canonical ordered-sector distance form. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Scattering

set_option autoImplicit false

/-- The actual ordered distance form is invariant under every radial motion. -/
theorem lineDistance_motion {c : Constants} (x : Realized c) (M : RadialMotion)
    (j n : ℕ) (v : x.H.E) :
    Guard.distanceForm c j (x.F.wave n (M.act x v)) = Guard.distanceForm c j (x.F.wave n v) := by
  cases M with
  | sign => exact lineDistance_sign x j n v
  | mate => exact lineDistance_mate x j n v
  | spatial y => exact lineDistance_spatial x y j n v
  | rotate A hA => exact lineDistance_rotation x A hA j n v

end QG.Scalar.Integration.RegisteredClockBlocks
