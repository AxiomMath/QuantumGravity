import QG.Scalar.Integration.Experiments.RegisteredUniformReadings

/-! The Newton gates and waits on the physical word use the supplied
low-square identity and late graph growth on that registration. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)
set_option quotPrecheck false in
local notation "energy" => (elementaryBoundary c).boundary.fock.energy

/-- Use the same physical word and chosen trial for the opening and
the seven waits on a registration with the supplied square identity. -/
theorem newton_of_square (hη : 0 ≤ η)
    {motion : Bool → NewtonLocalGroup c} {s : Schedule} {first : ℕ} {distance other : ℕ → ℝ}
    {shell : ℕ → Op completedHilbert} (W : PhysicalWord S Y motion s first distance other shell) :
    let Q := outerWord W.U₀ W.Ug W.Sa W.Ss W.R
    ∀ (F : FactorFamily (elementaryBoundary c)) {axes : WeightedAxes} {m k : ℕ → ℕ}
      (p : CutPlan F.finalLaws axes m) (_q : CutPlan F.stopLaws axes k)
      (o₀ : OperatingData completedHilbert),
      let o := RadialRegistration.operating S.core o₀
      F.particle = cal.particle →
      F.radial = RadialRegistration.factor S.core (S.bounds U hU) →
      F.regular = Z.regular Q →
      RegisteredLateGrowth F →
      NewtonLowSquare (D.factors F p o) completedSectors J₀ →
      PowerOrderOn energy F.placement.map univ (1/2) (1/2) →
      PowerOrderOn energy F.placement.map.symm univ 1 (5/6) →
      NewtonAt D collision S trial Y s distance F p o := by
  intro Q F axes m k p q o₀ o hp hr hz late low place reverse
  let bounds := S.bounds U hU
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have inverse := RegisteredSplitting.affine (x := base c) (U := Q.map.symm)
    (le_max_left 1 _) W.bands.inverse.affine zero_le_one
  obtain ⟨inv, upper, after⟩ := path_selected_energy S cal bounds Z Q F p q o
    (by decide) hη hp hr hz late (Barriers.threshold_pos c _) low
    (le_max_left 1 _) W.bands.affine (half_pos hB) (fun v hv => (W.bands.low v hv).1) inverse place reverse
  obtain ⟨wick, wait⟩ := W.calibration trial.stages trial.controls trial.positive
    trial.unbounded trial.width trial.cost trial.margin
  let Zg := (Z.regular (W.U₀.inverse.trans W.Ug)).map
  have mapEq : (Z.regular Q).map =
      Zg.trans ((W.Sa.map.trans W.Ss.map).symm.trans W.R.map.symm) :=
    LinearIsometryEquiv.ext fun _ => rfl
  refine ⟨low, upper, inv, ?_⟩
  intro colour
  have dyads : NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy (Z.regular Q).map
      completedSectors (c.mass * S.blocks.a) (trial.stages.rows S.design) := by
    rw [mapEq]
    exact NewtonMomentumColumns.dyads_trans S.design rfl trial.controls trial.positive
      trial.unbounded trial.bounds
      (NewtonMomentumWick.columns S.design rfl trial.cost trial.bounds (wick colour)) W.soft
  let pack : Packets (D.final F p o) := newtonRestrictedPackets D.positive D.chart
    (RadialRegistration.atCut F p o S.core.fullSignedPackets)
  let R : Canonical.RadialProduct.Data pack (adjusted A collision.adjustment) (D.factors F p o) :=
    newtonRestrictedRadial D.positive D.chart (rareReturnRegisteredRadial S bounds F hr p o)
  have momentumTrial : NewtonMomentumTrial R (lateShear c) completedSectors whiteBasis :=
    (newton_selected_dyads S trial.stages trial.trial trial.resolution hU
      bounds (Z.regular Q) dyads D F hr hz p o).2
  have paid := @gateLimits_registered_placed c r₀ cap horizon D axes m F p o
    low upper inv pack (adjusted A collision.adjustment) R after momentumTrial
  refine ⟨paid.1, ?_⟩
  intro flights
  have waitWord : NewtonTrialFits D.e D.S D.δ (fun z _ t =>
      NewtonBandWait (lateShear c) completedSectors (Z.regular Q).map (c.mass * S.blocks.a)
        (trial.stages.rows S.design) z (D.e.flow (energyData c z) t) t .joint) := by
    intro a q f e hc
    filter_upwards [wait D flights a q f e hc] with y test hPos ht z g hz entry
    rw [mapEq]
    exact (test hPos ht z g hz entry).trans W.soft
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU, trial.resolution]
  have exit := newton_einstein_wait S trial.stages trial.trial bounds hFlat D (Z.regular Q)
    (weight := .joint) waitWord F hr hz p o
  have result := paid.2 exit
  exact ⟨result.1, result.2.1, result⟩

end QG.Scalar.Integration.Marked
