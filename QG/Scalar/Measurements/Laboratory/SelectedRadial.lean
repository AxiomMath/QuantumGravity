import QG.Scalar.Integration.Propagation.RegisteredFamilyPowers
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Scattering.Radial.RadialSelection

/-! Joint orders of the selected regular and radial factors on the base chart. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson Fields Scattering

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The selected radial comparison already supplies both joint bounds on
its original Fock space, where the regular factor's bounds also hold. -/
theorem selected_radialOrders {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q : FactorMap (elementaryBoundary c))
    (hQ : QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) Q.map) :
    QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar)
      ((Z.regular Q).map.trans (RadialRegistration.factor S.core b).map) := by
  exact QG.Scalar.Integration.JointOrders.compose (Z.numberGraphs Q hQ) ⟨b.graphs.2.2.1, b.graphs.2.2.2⟩

end QG.Scalar.Measurements.Laboratory
