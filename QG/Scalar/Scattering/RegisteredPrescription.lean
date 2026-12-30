import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Scattering.LowerClock.LowerGainRegistered

/-! See `sp:II:particle-clock` and `sp:II:low-clock`. Both registered fits use the
operating comparison of the full signed realization. The calibration and the lower gains
refer to its packets on the final cut. -/

noncomputable section
namespace QG.Scalar.Scattering.RadialRegistration.Selection
open ScalarModel Witness Boson Canonical QG.Approximation ParticleCalibration

variable {c : Constants} {A : CollisionData} (S : Selection c A)
local notation "V₀" => physicalReserveData S.core.fullSignedRealization S.blocks
  (trialPhysicalLogCutoff c) S.reserve

set_option maxHeartbeats 1800000 in
/-- Keep the fitted edges, both end graphs and the prescribed generators
when specializing the first two maps. The other six maps are parameters. -/
theorem registeredPrescription {D : ℝ} {T : Table c}
    (C : Calibration c S.design.windows S.fit.region.carrierStart D S.blocks.trialPower T)
    {U : UpperClock.Data S.design V₀} (b : PhysicalRadialBounds S.low U)
    (Z V B K O E : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (o s : OperatingData completedHilbert) :
    let F := family C.particle (factor S.core b) Z V B K O E
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let ops := operating S.core o
    let q := atCut F plans.1 ops S.core.fullSignedPackets
    let f := QG.Scalar.Integration.registeredFactors F plans.1 ops
    QG.Scalar.Integration.RegisteredPair F plans.1 plans.2 ops s ∧
    Calibrated q A f S.design.windows S.fit.region.carrierStart ∧
    ∃ R : RadialProduct.Data q A f,
      R.M = S.mesh ∧ R.low.apply = S.low.apply ∧ R.upper.fit.map = U.fit.map ∧
      (∀ out, R.EndGraphBounds out) ∧ LowerClockPrescription R.low ∧
      ∀ {loss : ℝ}, 0 < loss → loss < 1 →
        ∀ j ℓ : ℕ, AppliedLowerGain R completedSectors loss j ℓ := by
  intro F plans ops q f
  obtain ⟨reg,hcal⟩ := S.register C b Z V B K O E m k o s
  exact ⟨reg,hcal,S.registeredLowerGain b F rfl plans.1 o⟩

end QG.Scalar.Scattering.RadialRegistration.Selection
