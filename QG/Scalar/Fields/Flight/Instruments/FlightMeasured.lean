import QG.Scalar.Dynamics.Einstein.FactorEinstein
import QG.Scalar.Dynamics.Einstein.MeasuredSteps
import QG.Scalar.Dynamics.Einstein.ScheduledRate
import QG.Scalar.Dynamics.Radiation.ApertureData

/-! Recover the marked comparison on the measured cut before the last projection to the
numbered Einstein and radiation statements. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.AnnularFrame Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Radiation.Aperture

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
/-- The same signed prices, calibration and active comparisons as in Volume II give the
marked return input on the measured field. Only first power orders of the particle factor
enter. -/
theorem flight_measured_marks {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (trial : Aperture.Trial S.fit completedSectors b widths C)
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    (hδ : 0 < δ) (onsets : TrialOnsets S.design.windows)
    (pay : ∀ᶠ t : ℝ in atTop, rareReturn_scheduledClosing_stageThreshold
      (S.design.windows.stage t) ≤ t)
    {motion : Bool → NewtonLocalGroup c} (rotation : NewtonLocalRotation Z motion)
    {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell)
    (space : (opening_square_space Y onsets S.design.g).choose ≤ d)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    (particle : PowerOrderOn (base c).F.energy cal.particle.map univ 1 1 ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ 1 1)
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    MeasuredSteps word D F p o →
    ∀ W, Canonical.GoodFamily (D.background F p o) W →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S (D.factors F p o) completedSectors W := by
  intro Q rad P F p o steps W good
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (registeredFactors F p o) rfl rfl).1.2.2
  have hReg : JointOrders (completedSectors.fock c.hbar) (D.factors F p o).regular :=
    Z.numberGraphs Q word.joint
  have calibrated :=
    RegisteredOpeningColumns.calibratedAt S cal rad F p (registeredPlans F m k).2 ps G rfl rfl
  have sharp := sharpTrueEnergy_registered F p o calibrated zero_le_one particle
  have low : SoftOrbitFlight (D.factors F p o) completedSectors S.design.windows.stage :=
    (soft_orbit_factors D S cal rad Z binding clock occupied emission Q V m k ps G).2
  have radial := (trial_proof% orbit_radial_factors
    [EinsteinStages ↦ Aperture.Stages, high_trial_schedule ↦ Scheduled.schedule,
     ChosenTrial ↦ Aperture.Trial]) D S cal rad Z trial hU
    binding clock occupied emission Q V m k ps G
  obtain ⟨transport,active⟩ := steps.1 W good
  have track := registered_orbit_active word D F p o rfl rotation pay
    hδ onsets space hFirst low radial transport good active
  exact track.marks (B := whiteBasis) rfl rfl assigned hReg calibrated.particle
    particle.1 sharp.1 good

end QG.Scalar.Fields
