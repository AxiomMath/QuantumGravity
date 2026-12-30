import QG.Scalar.Fields.Newton.Cubic.NewtonSelectedKicks
import QG.Scalar.Dynamics.Einstein.ScheduledRate
import QG.Scalar.Dynamics.Radiation.ApertureData

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open Scattering.ParticleCalibration
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Radiation.Aperture

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 16384
set_option maxHeartbeats 36000000

/-- The uniform affine opening RMS on the installed aperture and the selected physical word. -/
theorem aperture_kicks :
    ∀ {n : ℕ} (c : Constants)
      (cube : WickVertexCubeFamily n),
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : Aperture.Trial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert),
      let D := newtonKickSlab D₀ S.fit.region.a_pos
      RegisteredCutOrders (D.final F p o) →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      NewtonKicks (D.field F p o) (D.background F p o) :=
  @(trial_proof% newton_selected_kicks
    [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
     ChosenTrial ↦ Aperture.Trial, newtonSignedRate ↦ Scheduled.signedRate])


end QG.Scalar.Integration.Marked
