import QG.Scalar.Integration.Experiments.RegisteredCommonChart
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower
import QG.Scalar.Laboratory.Newton.Shear.NewtonRadialRestriction

/-! The selected radial comparison on the smaller sourced chart. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Witness QG.Approximation Canonical Scattering

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "ops" => RadialRegistration.operating S.core o

/-- The registered packets restricted to the smaller chart. -/
def newtonSelectedPackets : Packets (D.final F p ops) :=
  { RadialRegistration.atCut F p ops S.core.fullSignedPackets with }

/-- The physical comparison at arbitrary operating data with the
chosen collision generator, on the smaller chart for both experiments. -/
def newtonSelectedRadial (b : PhysicalRadialBounds S.low U)
    (hr : F.radial = RadialRegistration.factor S.core b) :
    RadialProduct.Data (newtonSelectedPackets S D F p o) A (D.factors F p ops) :=
  QG.Scalar.Laboratory.newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S b F hr p o)

/-- The two applied trial objects on the restricted chart can be
computed before choosing the cut and its operating data. -/
theorem newton_selected_radial (b : PhysicalRadialBounds S.low U)
    (hr : F.radial = RadialRegistration.factor S.core b) :
    let R := newtonSelectedRadial S D F p o b hr
    R.upper.fit.flat = U.fit.flat ∧ R.upper.fit.map = U.fit.map ∧
    R.pulse.apply = (delayCanonicalPulse S.core.fullSignedPackets A S.design
      (trialPhysicalLogCutoff c)).apply := by
  exact ⟨rfl,rfl,rfl⟩

end QG.Scalar.Fields
