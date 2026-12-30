import QG.Scalar.Scattering.Radial.RadialSelection

/-! The prescribed lower pair and collision are chosen once, before
either upper delay. Keep the bounds on all extensions of the fit. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering Canonical Canonical.RadialDelay

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Use the lower clock from the physical radial comparison at every
choice of the delay and every signed continuation list. -/
def OrbitDelayLower {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) (Y : LowerClock.Data S.core.fullSignedPackets A
      (trialPhysicalLogCutoff c) canonicalActiveBands (c.mass * S.mesh.B)) : Prop :=
  ∀ {d : Design c S.mesh}
    (U : UpperClock.Data d
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)),
    S.mesh.B < d.windows.high → FittedClassMatch U.fit → FittedCountBound U.fit →
      PhysicalRadialBounds Y U

end QG.Scalar.Dynamics.Einstein
