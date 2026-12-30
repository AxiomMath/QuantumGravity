import QG.Scalar.Integration.Propagation.RegisteredRadialPrices
import QG.Scalar.Integration.Splitting.RegisteredSplittingSelection
import QG.Scalar.Scattering.Collision.Mixed.SmoothMixedCollision

/-! The laboratory prices can be fixed after the regular factor and
the ordinary placement. They hold on the later signed frame even
when its test lists contain the full experimental placement. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.RegisteredContinuation

open ScalarModel Witness Boson Fields Scattering QG.Scalar.Measurements.Laboratory
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {A : CollisionData} {ρ : ℝ}
    (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))

local notation "π₀" => completedSectors.fock c.hbar
local notation "E" => completedSectors.jointEnergy c.hbar 1
local notation "X" => S.core.fullSignedRealization
local notation "Data₀" => Canonical.UpperClock.Data S.design
  (physicalReserveData X S.blocks (trialPhysicalLogCutoff c) S.reserve)

variable {massFloor : ℝ} {layer : ℕ} (hm : S.mesh.B < massFloor)
    (hh : S.mesh.B < S.design.windows.high) (hl : 0 < layer)
    (hStart : (2 : ℝ)^(layer+1) ≤ S.design.windows.high)

include hm hh hl hStart

/-- The two signs of the regular factor on the vacuum already give
a nonempty family of extensions. Only the orders of the common prefix
are taken from this test. -/
private theorem has_extension (U : Unitary completedHilbert completedHilbert) :
    ∃ Y : Data₀, Y.fit = S.fit := by
  let T := fun (_ : ℕ) (b : Bool) (_ : Unit) (_ : ℕ) =>
    unitaryOp (H := completedHilbert) (if b then U else U.symm)
  obtain ⟨Y, _, hY, _⟩ := S.exists_factor hm hh layer hl hStart (fun _ => 1)
    T (fun _ _ => {completedSectors.vac}) (fun _ _ => isCompact_singleton.totallyBounded)
    (fun _ _ _ b _ => by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      change ‖(if b then U else U.symm) v‖ ≤ 1 * ‖v‖
      rw [LinearIsometryEquiv.norm_map, one_mul])
    (fun _ _ _ _ => (finite_range _).isCompact.totallyBounded)
  exact ⟨Y, hY⟩

/-- Both sequences are fixed before the exchange, the opening and
every radial continuation of the fit. The final stage threshold can
depend on the installed factors. -/
theorem fitted_prices
    (frozen : UpperFrozenReserve (packets (base c)) (adjusted A collision.adjustment))
    {n j₀ : ℕ} {η : ℝ} {cube : WickVertexCubeFamily n}
    (Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    (hQ : JointOrders π₀ Q.map) (hV : JointOrders π₀ V₀.map) :
    ∃ P R : ℕ → JointPrice, ∀ (U : Data₀) (hU : U.fit = S.fit)
      (r : Registration c) (V : Unitary completedHilbert completedHilbert),
      r.F.placement.map = V₀.map.trans V →
      r.F.regular.map.trans r.F.radial.map =
        (Z.regular Q).map.trans (RadialRegistration.factor S.core (S.bounds U hU)).map →
      CutGrowth E (unitaryOp V) 1000 → CutGrowth E (unitaryOp V.symm) 1000 →
      CutGrowth E (unitaryOp (finalLateMap r.F)) 5 →
      CutGrowth E (unitaryOp (finalLateMap r.F).symm) (5/3 * 5) →
      ∀ᶠ k in atTop, (P k).Controls c (r.x.J.trans r.x.energyMap) ∧
        (R k).Controls c (r.x.J.trans r.x.energyMap).symm := by
  have ordinary := (collision.installation (packets (base c))).2.2.2.1
  have ext := has_extension collision S hm hh hl hStart (Z.regular Q).map
  obtain ⟨B, C, prices⟩ :=
    regular_radial_prices S ordinary frozen ext (Z.numberGraphs Q hQ)
  let W := fun u : {U : Data₀ // U.fit = S.fit} =>
    (Z.regular Q).map.trans (RadialRegistration.factor S.core (S.bounds u.val u.property)).map
  obtain ⟨P, R, h⟩ := uniform_composition_prices (c := c) V₀.map hV W
    (PW := B) (QW := C) (fun u => (prices u.val u.property).1)
    (fun u => (prices u.val u.property).2)
  exact ⟨P, R, fun U hU => h ⟨U, hU⟩⟩

end QG.Scalar.Integration.RegisteredContinuation
