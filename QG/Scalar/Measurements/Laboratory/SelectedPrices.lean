import QG.Scalar.Measurements.Laboratory.ElementaryPlacement
import QG.Scalar.Measurements.Laboratory.SwapOrders
import QG.Scalar.Laboratory.Communication.Controllers.JointComposition
import QG.Scalar.Measurements.Laboratory.SelectedRadial

/-! Choose the two sequences of joint graph prices before any
laboratory bins, registration or marked opening are selected. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson Fields Scattering QG.Scalar.Integration

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

/-- Uniform over the announced projections and all the marked
continuations at the specified late orders. -/
def Prepriced (c : Constants) (V₀ W : Unitary completedHilbert completedHilbert)
    (P Q : ℕ → JointPrice) : Prop :=
  ∀ (Y : ElementaryPlan c P Q) (r : Registration c) (U : Unitary completedHilbert completedHilbert),
    Y.Swap U → r.F.placement.map = V₀.trans U → r.F.regular.map.trans r.F.radial.map = W →
    CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (finalLateMap r.F)) 5 →
    CutGrowth (completedSectors.jointEnergy c.hbar 1) (unitaryOp (finalLateMap r.F).symm) (5/3 * 5) →
    ∀ᶠ k in atTop, r.priced (P k) (Q k)

/-- Take the original non-laboratory placement and the selected outer
regular factor. These prices can now be used in elementaryPlan. -/
theorem selected_prices {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    (hQ : JointOrders (completedSectors.fock c.hbar) Q.map)
    (hV₀ : JointOrders (completedSectors.fock c.hbar) V₀.map) :
    ∃ P R : ℕ → JointPrice, Prepriced c V₀.map
      ((Z.regular Q).map.trans (RadialRegistration.factor S.core b).map) P R := by
  obtain ⟨P,R,h⟩ := exists_jointCompositionPrices (c := c) V₀.map _ hV₀
    (selected_radialOrders S b Z Q hQ)
  refine ⟨P,R,fun Y r T hT hp hw => ?_⟩
  obtain ⟨hL,hR,_⟩ := hT.growth
  exact h r T hp hw hL hR

end QG.Scalar.Measurements.Laboratory
