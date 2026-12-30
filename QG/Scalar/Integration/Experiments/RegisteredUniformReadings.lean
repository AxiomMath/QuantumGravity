import QG.Scalar.Integration.Experiments.RegisteredMarkedReadings
import QG.Scalar.Laboratory.Paths.NewtonMarkedGates

/-! One marked floor for all calibrations and all upper frames.
The continuation lists may depend on the physical word at that floor. -/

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
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
    (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)

local notation "J₀" => Barriers.threshold c (D.e.bound * D.e.small)

/-- Recalibrating the radial source after the distance tests never
requires moving the floor or changing the fine trial. -/
def BeforeFrames (N : ℕ) : Prop :=
  ∀ {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit), Readings D collision S trial cal hU Y N

theorem eventually_before_frames (hAdj : A.adjust = 0) (act : FittedFieldAction S.fit)
    (hη : 0 ≤ η) :
    ∀ᶠ N : ℕ in atTop, BeforeFrames D collision S trial Y N := by
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have hJ : 0 < J₀ := Barriers.threshold_pos c _
  filter_upwards [Z.outer_strips, eventually_dated_on_marked collision S hAdj hB hJ,
    newton_marked_gates D] with N strips dated gate
  intro σ ℓ hℓ cal U hU s hs motion first distance other shell W Q
  refine ⟨strips Q W.bands, Z.numberGraphs Q W.joint, ?_⟩
  intro τ C₀ K sched T O M H V m k ps G P F p q o X f R hK depths copies
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU, trial.resolution]
  refine ⟨hFlat, ?_⟩
  intro d hd carrier head E high
  have floor : N ≤ d.s.floor := by rw [hd, hs]
  constructor
  · intro one grid frames poles
    refine dated cal hU act Z Q V W.bands W.free W.split M H m k ps G d E floor carrier head
      high copies one ?_ frames poles
    rw [hd]
    exact grid
  · intro forward reverse
    let near := nearTest c S.design.g distance
    let stage := fun j => S.design.windows.stage (r j)
    let opening := NewtonMomentumColour c s visible stage Y.K (Y.A true) near
    let signed := NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
      NewtonTurnFlight s visible stage Y.K (Y.A true) near (lateShear c)
        (c.mass * S.blocks.a) (trial.stages.rows S.design) z (D.e.flow (energyData c z) t) t)
    have install := gate S cal (S.bounds U hU) Z Q hU hη hB W.bands trial.stages trial.trial
      trial.resolution (opening := opening) (signed := signed)
    obtain ⟨wick, wait⟩ := W.calibration trial.stages trial.controls trial.positive
      trial.unbounded trial.width trial.cost trial.margin
    let Zg := (Z.regular (W.U₀.inverse.trans W.Ug)).map
    have mapEq : (Z.regular Q).map =
        Zg.trans ((W.Sa.map.trans W.Ss.map).symm.trans W.R.map.symm) :=
      LinearIsometryEquiv.ext fun _ => rfl
    refine install ?_ ?_ M hK depths copies H.admitted H.cosine H.sine V m k ps G
      d floor carrier head E (half_le_self hJ.le) high forward reverse
    · intro colour
      rw [mapEq]
      exact NewtonMomentumColumns.dyads_trans S.design rfl trial.controls trial.positive
        trial.unbounded trial.bounds
        (NewtonMomentumWick.columns S.design rfl trial.cost trial.bounds (wick colour)) W.soft
    · intro paths a q f e hc
      filter_upwards [wait D paths a q f e hc] with y test hPos ht z g hz entry
      rw [mapEq]
      exact (test hPos ht z g hz entry).trans W.soft

end QG.Scalar.Integration.Marked
