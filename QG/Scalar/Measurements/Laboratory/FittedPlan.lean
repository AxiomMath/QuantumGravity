import QG.Scalar.Integration.Propagation.RegisteredFittedPrices
import QG.Scalar.Measurements.Laboratory.MotionFactor

/-! Fix the experiment at the chosen radial fit. The upper-frame continuation will see the
actual extended placement in its lists. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Witness Boson Fields QG.Scalar.Integration Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- One calendar for every later frame continuing this fit, with both
graph prices derived from the unextended data. -/
theorem fitted_plan {c : Constants} {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {massFloor : ℝ} {layer : ℕ} (hm : S.mesh.B < massFloor)
    (hh : S.mesh.B < S.design.windows.high) (hl : 0 < layer)
    (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    {n j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily n}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    (hQ : JointOrders (base c).F Q.map) (hV₀ : JointOrders (base c).F V₀.map)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ (P₁ P₂ : ℕ → JointPrice) (Y : ElementaryPlan c P₁ P₂)
      (s : ∀ j, Y.start ≤ j → Bins S.mesh j),
      (∀ v, SquareCap (base c) R v → (Y.factor s).map v = v) ∧
      ∀ (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
        (hU : U.fit = S.fit),
        Prepriced c V₀.map ((Z.regular Q).map.trans
          (RadialRegistration.factor S.core (S.bounds U hU)).map) P₁ P₂ := by
  obtain ⟨P₁,P₂,bills⟩ := RegisteredContinuation.fitted_prices collision S hm hh hl hStart
    frozen Z Q V₀ hQ hV₀
  obtain ⟨Y,s,square⟩ := ElementaryPlan.exists_on_mesh c P₁ P₂ S.mesh R hR
  refine ⟨P₁,P₂,Y,s,square,?_⟩
  intro U hU Y' r L hL hp hw
  obtain ⟨fwd,inv,_⟩ := hL.growth
  exact bills U hU r L hp hw fwd inv

end QG.Scalar.Measurements.Laboratory
