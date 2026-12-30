import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadRoundClock
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial

/-! Apply the rounded phase before the choice of upper frame. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering

set_option autoImplicit false

variable {c : Constants} {B : CollisionData} (S : RadialRegistration.Selection c B)

/-- The clock used to choose the detectors depends on the fitted spectral measure
and the physical pulse. It is available for every later continuation. -/
def broadTrialClock : ℝ → Unitary completedHilbert completedHilbert :=
  broadRoundClock c S.mesh S.fit.flat
    (delayCanonicalPulse S.core.fullSignedPackets B S.design (trialPhysicalLogCutoff c)).apply

end QG.Scalar.Dynamics.Radiation
