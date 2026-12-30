import QG.Scalar.Dynamics.Einstein.ScheduledMotion
import QG.Scalar.Dynamics.Einstein.ScheduledRate
import QG.Scalar.Dynamics.Einstein.MeasuredDelays

/-! The laboratory family is closed under both the original flight
and the delayed shrinking flights. Their cut estimates use the same
signed polynomial bank and the aperture price paid before the mesh. -/

noncomputable section

open Filter Set
open QG.Scalar.Dynamics.Radiation.Aperture

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

/-- Use the high price before the mesh with the signed rate of this
trial family at the same physical shell scale. -/
def measuredRate (c : Constants) (C : ℝ) (widths : ℕ → ℝ)
    (price : ℕ → ℕ → ℝ) (a : ℝ) (bits : ℕ → ℕ) : ℕ → ℝ :=
  highStageRate (highSignedRate c C widths a bits (signedRate c C widths a bits)) price

/-- Retain a common radius, size and time before either delay.
The angular input here is the one supplied by aperture_chosen_trial. -/
theorem measured_delays : ∀ c : Constants,
    ∃ a₀ > (0:ℝ), a₀ ≤ openingScaleCap c ∧
    ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} (S₀ : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (original : Trial S₀.fit completedSectors b widths C),
      S₀.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ widths j) → Angular S₀.design original.stages →
    ∃ r₁ > (0:ℝ), ∃ δ₁ > (0:ℝ), ∃ τ₁ > (0:ℝ),
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon),
      r₀ ≤ r₁ → cap ≤ δ₁ → horizon ≤ τ₁ →
    ∀ (S : RadialRegistration.Selection c A)
      (trial : Trial S.fit completedSectors b widths C),
      Agreement S₀ original S trial → Angular S.design trial.stages →
    ∀ {visible : ℕ} {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j},
      (∀ j, width j ≤ ℓ j) →
      WindowTests E (newtonWindowCost cost
        (measuredRate c C widths (Radiation.broadThinJointCost widths
          (orbitCalibrationCost c hℓ)) S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∀ s : Schedule, ∃ space : ℕ → ℝ,
    ∀ {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
      ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
          (einsteinTable c ℓ hℓ))
        {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
      F.radial = RadialRegistration.factor S.core rad → F.particle.map = cal.particle.map →
      MeasuredSteps word D F p (RadialRegistration.operating S.core o) :=
  @(trial_proof% eventually_measured_delays
    [EinsteinStages ↦ Radiation.Aperture.Stages, high_trial_schedule ↦ schedule,
     HighTrialAngular ↦ Radiation.Aperture.Angular, ChosenTrial ↦ Radiation.Aperture.Trial,
     newtonSignedRate ↦ Scheduled.signedRate, QG.Scalar.Integration.Marked.measuredRate ↦ measuredRate,
     newtonDyadValue ↦ dyadValue, newtonSignedValue ↦ signedValue, highTrialRow ↦ trialRow, highBank ↦ bank,
     HighSolvedArc ↦ SolvedArc, Radiation.BroadTrialArc ↦ Arc,
     high_selected_strong ↦ Radiation.Aperture.strong,
     OrbitBankAgreement ↦ Agreement, OrbitUnitScreen ↦ Scheduled.Screen,
     OrbitUnitMotion ↦ Scheduled.Motion])

end QG.Scalar.Dynamics.Einstein.Scheduled
