import QG.Scalar.Dynamics.Einstein.Transport.OrbitActive
import QG.Scalar.Dynamics.Radiation.Trials.BroadReached

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The reached comparisons for motion, response and radiation.
The calibration and the radial product are fixed by the word.
The two uses of the signed history have the very same tangent. -/
def MeasuredSteps {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert) : Prop :=
  let e := D.background F p o
  let f := D.factors F p o
  (∀ V, Canonical.GoodFamily e V →
    OrbitTransport e D.S ∧ OrbitActiveSteps word e f completedSectors V) ∧
  ∀ {L b}, SmallSignal L b →
    ResponseActiveSteps S Z word D.e f completedSectors L b ∧
    Radiation.BroadFarSteps S.design.windows δ S.blocks.a D.e e f completedSectors L b
      (fun _ _ => True)

end QG.Scalar.Dynamics.Einstein
