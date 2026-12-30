import QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeEntrance
import QG.Scalar.Integration.Placement.RegisteredOrderedSelection
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! The paid spectral entrance on both cuts of the same restricted slab. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredPaidEntry

open ScalarModel Witness Boson QG.Approximation QG.Spectral
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open RegisteredContinuation (WindowTests)
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

/-- At each positive scale, the same graph price controls both restricted
cuts on every incident graph pair. -/
def PaidEntrance (c : Constants) (size : ℕ → ℝ) (hSize : ∀ j, 0 < size j)
    (r₀ : ℕ → ℝ) : Prop :=
  ∀ {A : CollisionData} (S : RadialRegistration.Selection c A) {σ : ℝ}, 0 ≤ σ →
    ∀ (I : ScheduleInputs) (cost : ℕ → ℝ),
      WindowTests I (einsteinEnergyStageCost c r₀ cost) S.design.windows S.blocks.trialPower →
      ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c size hSize))
        {U : Canonical.UpperClock.Data S.design
          (physicalReserveData S.core.fullSignedRealization S.blocks
            (trialPhysicalLogCutoff c) S.reserve)}
        (b : PhysicalRadialBounds S.low U) (F : FactorFamily (elementaryBoundary c))
        {axes : WeightedAxes} {m k : ℕ → ℕ}
        (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
        (ps : CalibrationFit → List Probe) (G : Grants),
        F.particle = cal.particle → F.radial = RadialRegistration.factor S.core b →
        ∀ {radius cap horizon : ℝ} (D : RegisteredSlab c radius cap horizon)
          {L : ℝ}, 0 < L →
          let x := D.final F p (operating S F ps G .final)
          let ycut := D.stopped F q (operating S F ps G .stopped)
          ∃ K ≥ (0 : ℝ), ∀ (u y : completedHilbert.E), Graph (x.F.energy.power (23/15)) u y →
            x.F.energy.graphBound (23/15) (x.energyMap (x.F.scaling L u)) (K * ‖y‖) ∧
            ycut.F.energy.graphBound (23/15) (ycut.energyMap (ycut.F.scaling L u)) (K * ‖y‖)

/-- The Einstein-energy stage price is chosen before the windows.
The calibrated selection supplies the radial end used at the entrance. -/
theorem exists_stagePrice (c : Constants) (size : ℕ → ℝ) (hSize : ∀ j, 0 < size j) :
    ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧ PaidEntrance c size hSize r₀ := by
  obtain ⟨r₀, hr₀, paid⟩ := Fields.response_paid_registered_initial_spectral_entrance c size hSize
  refine ⟨r₀, hr₀, ?_⟩
  intro A S σ hσ I cost hWindow cal U b F axes m k p q ps G hp hr radius cap horizon D L hL
  let o := operating S F ps G .final
  have calibrated := RegisteredOpeningColumns.calibratedAt S cal b F p q ps G hp hr
  obtain ⟨R, hR⟩ := calibrated.radial
  obtain ⟨K, hK, entrance⟩ := paid σ hσ I cost hWindow cal p o hp R (hR false) hL
  exact ⟨K, hK, fun u y hy => ⟨entrance u y hy, entrance u y hy⟩⟩

end QG.Scalar.Integration.RegisteredPaidEntry
