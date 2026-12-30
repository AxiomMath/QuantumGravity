import QG.Scalar.Dynamics.Radiation.TrialSpecialization
import QG.Scalar.Dynamics.Radiation.SharpApertureInactive
import QG.Scalar.Dynamics.Radiation.ApertureData
import QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors

/-! Off the strict gap the signed wait and the final observation both
use the inactive charge projection on this very trial. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation.Aperture

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Approximation Fields QG.Spectral
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (windowSet)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private paths_of_steps from QG.Scalar.Dynamics.Radiation.ClosingListPricedFactors

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

private theorem inactive_cut {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : Trial S.fit completedSectors b ℓ C₀)
    {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (hIntervals : BroadIntervals c S.design.windows L y)
    (h : BroadInputs (base c) L R D v) (k : ℕ) :
    ∀ᶠ n in atTop,
      let d := L n * xNorm 0 (y n) ^ 2
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      L n ^ (99/100 : ℝ) / 4 ≤ d →
      d - ‖L n • flux (y n)‖ ≤ L n ^ (95/100 : ℝ) →
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ (L n ^ k)⁻¹ * D n ∧ ‖z‖ ≤ 2 * D n ∧
        S.fit.region.active z = 0 ∧ (base c).F.energy.P (Icc (d/2) (2*d)) z = z ∧
        ∀ m, ∀ᵐ q ∂volume, (base c).F.wave m z q ≠ 0 → q ∉ windowSet c S.design.windows m :=
  aperture_inactive_cut S (fun r hr =>
    ⟨(trial.stages.paid r hr).choose_spec.2.2,trial.stages.cone r hr⟩)
    hL hy hIntervals h k

theorem paths :
    ∀ {c : Constants} {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
    (_trial : Trial S.fit completedSectors bits widths C)
    {n j₀ visible : ℕ} {cube : WickVertexCubeFamily n}
    {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a} (_hδ : 0 < δ)
    {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (onsets : TrialOnsets S.design.windows)
    {motion : Bool → NewtonLocalGroup c} (_rotation : NewtonLocalRotation Z motion)
    {first : ℕ} {s : Schedule} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first d d' shell) (_prices : RadiationWordPrices S word onsets)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (hU : U.fit = S.fit)
    {σ : ℝ}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    (V binding clock occupied emission : FactorMap (elementaryBoundary c))
    (_pay : ∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let rad := S.bounds U hU
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let e := D.background F p o
    let f := D.factors F p o
    PositiveClockSteps S.design.windows δ S.blocks.a D.e e f completedSectors →
      PositiveClockPaths S.design.windows e f completedSectors :=
  @(trial_proof% paths_of_steps [ChosenTrial ↦ Trial, high_inactive_cut ↦ inactive_cut])

end QG.Scalar.Dynamics.Radiation.Aperture
