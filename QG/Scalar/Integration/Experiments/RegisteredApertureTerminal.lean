import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEntanglement
import QG.Scalar.Dynamics.Einstein.ScheduledRate
import QG.Scalar.Dynamics.Radiation.ApertureData
import QG.Scalar.Dynamics.Radiation.ClosingListApertureValues

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open Scattering.ParticleCalibration
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Radiation.Aperture
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16384
set_option maxHeartbeats 36000000

/-- The terminal readings and entanglement on the installed aperture at its signed price. -/
theorem aperture_terminal :
    ∀ (c : Constants),
    ∃ a₀ > (0:ℝ), ∀ {n : ℕ} (cube : WickVertexCubeFamily n),
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Aperture.Trial S.fit completedSectors b ℓ C₀)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 ≤ η → 0 < δ → S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ {E : ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (Scheduled.signedRate c C₀ ℓ S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop,
      ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {σ : ℝ} {T : Table c}
        (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
        {U : Canonical.UpperClock.Data S.design
          (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)),
        F.particle = cal.particle →
        F.radial = RadialRegistration.factor S.core bnd →
        F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
        RegisteredCutOrders (D.final F p o) →
        NewtonLowSquare (D.factors F p o) completedSectors
          (Barriers.threshold c (D.e.bound * D.e.small)) →
        U.fit.flat = trial.trial.joint ∧
        NewtonPathReadings (D.field F p o) (D.background F p o) completedSectors := by
  intro c
  obtain ⟨a₀, ha₀, paid⟩ := (trial_proof% newton_paid_turns
    [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
     ChosenTrial ↦ Aperture.Trial, newtonSignedRate ↦ Scheduled.signedRate,
     newtonDyadValue ↦ Aperture.dyadValue, newtonSignedValue ↦ Aperture.signedValue]) c
  have readings := (trial_proof% newton_selected_rays
    [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
     ChosenTrial ↦ Aperture.Trial]) c
  refine ⟨a₀, ha₀, ?_⟩
  intro n cube
  filter_upwards [readings, newton_ray_spectral_rows c] with visible atVisible spect
  filter_upwards [paid cube] with j₀ useTurns
  intro r₀ cap horizon D A S b ℓ C₀ trial η δ Z Y hη hδ small slow E cost windows motion rotation s
  filter_upwards [atVisible D S trial Y rotation s, Y.raw] with first atWord raw
  intro d d' shell word arcs σ T cal U bnd hU F hp hr hz axes m p o orders low
  obtain ⟨colour, turns⟩ := useTurns D S trial Y hδ small slow windows arcs
  have rays := atWord word bnd hU F hr hz p o orders low turns
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have value : MomentumValue (D.field F p o) completedSectors := by
    have wick := (trial_proof% newton_momentum_colour
      [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
       newtonDyadValue ↦ Aperture.dyadValue])
      S trial.stages trial.controls trial.positive trial.unbounded trial.width trial.cost trial.margin
      (fun {_} hb x => newton_ray_opening_rows (U₀ := word.U₀) (Ug := word.Ug) rotation
        (fun i => spect Y.windows i (Y.common i)) word.localRows word.globalRows word.position
        zero_le_one hB Y.hidden (raw false) Y.ray (word.forms false) (word.forms true)
        (S.design.windows.unbounded.comp radialDyad_tendsto) hb x)
      colour word.tests.momentum
    have columns := (trial_proof% NewtonMomentumWick.columns
      [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
       newtonDyadValue ↦ Aperture.dyadValue]) S.design rfl trial.cost trial.bounds wick
    have mapEq : (Z.regular Q).map =
        (Z.regular (word.U₀.inverse.trans word.Ug)).map.trans
          ((word.Sa.map.trans word.Ss.map).symm.trans word.R.map.symm) :=
      LinearIsometryEquiv.ext fun _ => rfl
    have dyads : NewtonMomentumDyads c (QG.Geometry.einsteinChart c).energy (Z.regular Q).map
        completedSectors (c.mass * S.blocks.a) (trial.stages.rows S.design) := by
      rw [mapEq]
      exact (trial_proof% NewtonMomentumColumns.dyads_trans
        [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
         newtonDyadValue ↦ Aperture.dyadValue])
        S.design rfl trial.controls trial.positive trial.unbounded trial.bounds columns word.soft
    have momentumTrial := ((trial_proof% newton_selected_dyads
      [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule])
        S trial.stages trial.trial trial.resolution hU bnd (Z.regular Q) dyads D F hr hz p o).2
    let ops := RadialRegistration.operating S.core o
    have cutOrders : RegisteredCutOrders (D.final F p ops) := ⟨orders.forward, orders.inverse, orders.joint⟩
    have square : NewtonLowSquare (D.factors F p ops) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) := fun v => low v
    exact momentumTrial.value (newton_slab_assigned D F p ops) cutOrders (D.field F p ops)
      (D.background F p ops) rfl (D.centres F p ops le_rfl) square
  let w := D.field F p o
  let e := D.background F p o
  have hf := newton_slab_assigned D F p o
  have measurements := newton_calibration_of_limits w
    (fun a q f V h => newton_calibration_timing_of_terminal_rms w e h (rays a q f V h))
    (fun a _ _ _ h => value.mean hf (lateShear c) whiteBasis rfl a h.1)
    (fun a q f _ _ => newton_charge_of_ray_bills
      (newton_direct_ray_bill hf orders w (lateShear c) completedSectors whiteBasis rfl) a q f)
  have upper : PathUpperCore (D.final F p o) :=
    pathUpperCore_selected_forward Q (le_max_left 1 _) word.bands.affine (half_pos hB)
      (fun v hv => (word.bands.low v hv).1) S cal bnd Z (by decide) hη F p o hp hr hz
      (orders.forward (1/2) (by norm_num)) (Barriers.threshold_pos c _) low
  have gates := gateLimits_of_registered_value hf orders w completedSectors (lateShear c)
    whiteBasis rfl upper value.paths
  exact ⟨by rw [hU, trial.resolution], upper, value, rays, entanglement_of_gateLimits measurements gates⟩


end QG.Scalar.Integration.Marked
