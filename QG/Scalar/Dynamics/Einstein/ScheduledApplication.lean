import QG.Scalar.Dynamics.Einstein.ScheduledPrices
import QG.Scalar.Dynamics.Einstein.BindingApplication
import QG.Scalar.Dynamics.Radiation.AperturePath

/-! Volume II · Motion, stress and quadratic response. The scheduled projection supplies
the profile hypothesis for the signed comparison and the unit flow on the stage words.
The five-factor word and its support estimates use the rays of the common construction. -/

noncomputable section

open Filter Set
open QG.Scalar.Dynamics.Radiation.Aperture

namespace QG.Scalar.Dynamics.Einstein.Scheduled

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private paths_of_steps from QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

/-- One small slab before the two cuts. The installed profile controls
all the good histories, both high waits and the centred insertions. -/
theorem binding_dynamics : ∀ c : Constants,
    ∃ a₀ > (0:ℝ), ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∃ shell : ℕ → Op completedHilbert,
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 →
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) →
    ∀ (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (trial : Trial S.fit completedSectors bits widths C),
      S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, bits j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ widths j) → Angular S.design trial.stages →
      S.mesh.B < 1 → S.mesh.B < S.design.windows.high →
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high → FittedFieldAction S.fit →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
    ∀ {E : ScheduleInputs} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}, (∀ j, width j ≤ ℓ j) →
      WindowTests E (newtonWindowCost (bindingStageCost c hℓ)
        (measuredRate c C widths (Radiation.broadThinJointCost widths
          (orbitCalibrationCost c hℓ)) S.blocks.a bits))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows → S.design.windows.stage (2^S.blocks.trialPower) < j₀ →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      ∀ {r₀ cap horizon : ℝ}, 0 < r₀ → 0 < cap → 0 < horizon →
    ∃ D : RegisteredSlab c r₀ cap horizon,
    ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
    ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
        (einsteinTable c ℓ hℓ)),
    ∃ (s : Schedule) (first : ℕ) (d d' : ℕ → ℝ)
      (word : PhysicalWord S Y motion s first d d' shell)
      (N : ℕ) (τ : ℝ)
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (I : FactorMap (elementaryBoundary c))
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧ U.fit.flat = trial.trial.joint ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let w := D.field F p o
      let e := D.background F p o
      BindingReadings S D F m k ps G ∧ Canonical.EinsteinLimit w e D.S ∧ Canonical.Radiation w e :=
  @(trial_proof% eventually_binding_dynamics
    [EinsteinStages ↦ Radiation.Aperture.Stages, high_trial_schedule ↦ schedule,
     HighTrialAngular ↦ Radiation.Aperture.Angular, ChosenTrial ↦ Radiation.Aperture.Trial,
     newtonSignedRate ↦ Scheduled.signedRate, QG.Scalar.Integration.Marked.measuredRate ↦ measuredRate,
     newtonDyadValue ↦ dyadValue, newtonSignedValue ↦ signedValue, highTrialRow ↦ trialRow, highBank ↦ bank,
     HighSolvedArc ↦ SolvedArc, Radiation.BroadTrialArc ↦ Arc,
     OrbitBankAgreement ↦ Agreement, OrbitUnitScreen ↦ Scheduled.Screen,
     OrbitUnitMotion ↦ Scheduled.Motion,
     eventually_measured_delays ↦ measured_delays, paths_of_steps ↦ Radiation.Aperture.paths,
     physical_rays ↦ physical_rays])

end QG.Scalar.Dynamics.Einstein.Scheduled
