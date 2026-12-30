import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Integration.Experiments.RegisteredNewtonRays
import QG.Scalar.Laboratory.Newton.Flow.NewtonEinsteinDyads
import QG.Scalar.Laboratory.NewtonRegistered

/-! The chosen trial yields a momentum value for the registered physical word. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredNearby RegisteredContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

/-- Evaluate the momentum trial on the field of the given physical word. -/
theorem newton_word_value {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert} (word : PhysicalWord S Y motion s first d d' shell)
    (colour : NewtonMomentumColour c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (F : FactorFamily (elementaryBoundary c)) (hF : F.radial = RadialRegistration.factor S.core bnd)
    (hReg : F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R))
    {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (ho : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small))) :
    MomentumValue (D.field F p o) completedSectors := by
  have wick := (word.calibration trial.stages trial.controls trial.positive
    trial.unbounded trial.width trial.cost trial.margin).1 colour
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  have mapEq : (Z.regular Q).map =
      (Z.regular (word.U₀.inverse.trans word.Ug)).map.trans
        ((word.Sa.map.trans word.Ss.map).symm.trans word.R.map.symm) :=
    LinearIsometryEquiv.ext fun _ => rfl
  have dyads : NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy (Z.regular Q).map
      completedSectors (c.mass * S.blocks.a) (trial.stages.rows S.design) := by
    rw [mapEq]
    exact NewtonMomentumColumns.dyads_trans S.design rfl trial.controls trial.positive
      trial.unbounded trial.bounds
      (NewtonMomentumWick.columns S.design rfl trial.cost trial.bounds wick) word.soft
  have momentumTrial := (newton_selected_dyads S trial.stages trial.trial trial.resolution hU
    bnd (Z.regular Q) dyads D F hF hReg p o).2
  let ops := RadialRegistration.operating S.core o
  have orders : RegisteredCutOrders (D.final F p ops) := ⟨ho.forward, ho.inverse, ho.joint⟩
  have square : NewtonLowSquare (D.factors F p ops) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)) := fun v => low v
  exact momentumTrial.value (newton_slab_assigned D F p ops) orders (D.field F p ops)
    (D.background F p ops) rfl (D.centres F p ops le_rfl) square

end QG.Scalar.Laboratory
