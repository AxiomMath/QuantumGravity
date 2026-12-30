import QG.Scalar.Integration.Experiments.RegisteredApertureReturns
import QG.Scalar.Integration.Experiments.RegisteredExchangedLaboratory
import QG.Scalar.Dynamics.Einstein.FactorEinstein
import QG.Scalar.Dynamics.Einstein.ScheduledRate

/-! The two distance floors for the shifted clock and the Einstein
comparison on the same exchanged field. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Scalar.Laboratory Scattering
open Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation QG.Scalar.Measurements.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

open QG.Scalar.Dynamics.Radiation.Aperture

set_option backward.isDefEq.respectTransparency false in
/-- On the chosen aperture the lower clock and relative energy already
hold at the exchange. The signed steps on the same word imply both
limits with the same background, at every operating plan. -/
theorem eventually_aperture_motion {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : Aperture.Trial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      S.blocks.a ≤ openingScaleCap c →
    ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows → S.design.windows.stage (2^S.blocks.trialPower) < j₀ →
      (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
        rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∀ s : Schedule, (∀ k ≥ s.floor, s.χ k = fun t => normalizedScheduleGate (t / r k)) →
    ∀ᶠ first : ℕ in atTop, ∀ original originalSpecies : ℕ → ℝ,
    ∃ floor species : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ species ∧
    ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), floor ≤ d → species ≤ d' →
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    ∀ {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (hU : U.fit = S.fit)
      {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
      (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
        S.blocks.trialPower (einsteinTable c ℓ hℓ)),
      (∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
        PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) →
    ∀ (V binding clock occupied emission : FactorMap (elementaryBoundary c)),
      RadialRegistration.FieldTail Q V binding clock occupied emission →
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let r := QG.Scalar.Measurements.Laboratory.registered D F p o
    let e := D.background F p o
    ∀ {P₁ P₂ : ℕ → JointPrice} {lab : ElementaryPlan c P₁ P₂} {R : ShiftRows c},
      R.Enclosed → ExchangedCut r R lab →
      RelativeEnergy r.field ∧ LowClockLimits S.design.windows r.field e ∧
      (MeasuredSteps word D F p o → Canonical.EinsteinLimit r.field e D.S ∧
        Canonical.Radiation r.field e) := by
  have motionPrices := (trial_proof% eventually_einstein_factors
    [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
     ChosenTrial ↦ Aperture.Trial]) c cube true true
  filter_upwards [motionPrices, eventually_radiation_ready c cube] with visible clocks exits
  filter_upwards [clocks, exits] with j₀ prepare closing
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ small E cost rate windows
    onsets late pay motion rotation D s normalized
  have paid := eventually_atTop.2 ⟨_, pay⟩
  filter_upwards [prepare D₀ S trial Y hδ small windows onsets paid rotation s normalized,
    closing S Y hδ onsets rotation paid] with first prices detector
  intro original originalSpecies
  obtain ⟨x, y, hx, hy, active⟩ := prices original originalSpecies
  obtain ⟨floor, species, hf, hsp, radiation⟩ := detector s x y
  refine ⟨floor, species, hx.trans hf, hy.trans hsp, ?_⟩
  intro d d' shell word hd hd' Q U hU σ ℓ hℓ cal particle V binding clock occupied emission tail
    m k ps G P F p o r e P₁ P₂ lab R hR cut
  obtain ⟨relative, _, _, _, compare⟩ := active word (hf.trans hd) (hsp.trans hd')
    (S.bounds U hU) hU cal V binding clock occupied emission m k ps G cut.orders cut.square particle
  have hJ := Real.sqrt_pos.mpr (half_pos (Barriers.threshold_pos c (D.e.bound * D.e.small)))
  obtain ⟨lower, full, _⟩ := aperture_returns D S trial hδ onsets late rotation word
    (radiation word hd hd') hU cal m k ps G V binding clock occupied emission particle pay
    hJ tail cut.square cut.sharp cut.shift
  refine ⟨relative, lower, ?_⟩
  intro steps
  have response := (compare steps.1).2 (fun hs _ _ => (steps.2 hs).1)
  exact ⟨response cut.probe R hR cut.kick cut.confined, full steps⟩

end QG.Scalar.Integration.Marked
