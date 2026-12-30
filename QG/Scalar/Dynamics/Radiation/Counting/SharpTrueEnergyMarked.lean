import QG.Scalar.Dynamics.Radiation.Counting.SharpTrueEnergy
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! The paid energy identification on the marked opening and its
restriction to the common classical chart. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson QG.Approximation
open QG.Scalar.Integration Fields Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Integration.RegisteredEnergyOrigin (Probe Grants operating)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Choose the energy stage payment before the windows. After the marked
selection, the original cut and its common restriction use the same
calibration, placement and energy identification in both directions. -/
theorem sharpTrueEnergy_paid_marked (c : Constants) (ℓ : ℕ → ℝ) (hℓ : ∀ j, 0 < ℓ j) :
    ∃ paid : ℕ → ℝ, (∀ j, 1 ≤ paid j) ∧
      ∀ {A : CollisionData} (S : RadialRegistration.Selection c A) {σ : ℝ},
        0 ≤ σ → ∀ (I : ScheduleInputs) (cost : ℕ → ℝ),
        WindowTests I (einsteinEnergyStageCost c paid cost) S.design.windows S.blocks.trialPower →
        ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ))
        {U : Canonical.UpperClock.Data S.design
          (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (rb : PhysicalRadialBounds S.low U)
        {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
        (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
        (Q V : FactorMap (elementaryBoundary c))
        {N : ℕ} {τ : ℝ}
        {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
        {T : QG.Scalar.Binding.PrivateBinding.Table W N} {O : RegisteredReserveInputs (.marked T)}
        (M : Marked.Opening O) (H : M.Bounds)
        (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (grants : Grants)
        {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
        (p : ℝ), 0 ≤ p →
        let P := calibratedPrincipal S cal rb (Z.regular Q) V
        let F := M.family H P
        let plan := (registeredPlans F m k).1
        let o := operating S F ps grants CalibrationFit.final
        let x := finalCut F plan o
        let y := D.final F plan o
        (PowerOrderOn x.F.energy x.energyMap univ p p ∧
          PowerOrderOn x.F.energy x.energyMap.symm univ p p) ∧
        (PowerOrderOn y.F.energy y.energyMap univ p p ∧
          PowerOrderOn y.F.energy y.energyMap.symm univ p p) ∧
        (PowerOrderOn y.F.energy (D.factors F plan o).particle univ p p ∧
          PowerOrderOn y.F.energy (D.factors F plan o).particle.symm univ p p) := by
  obtain ⟨paid, hPaid, hParticle⟩ := sharpTrueEnergy_paid_particle c ℓ hℓ
  refine ⟨paid, hPaid, ?_⟩
  intro A S σ hσ I cost hWindow cal U rb a j₀ ε cube Z Q V N τ W T O M H
    m k ps grants r₀ cap horizon D p hp P F plan o x y
  have hw := RegisteredOpeningColumns.calibratedAt S cal rb F plan (registeredPlans F m k).2
    ps grants rfl rfl
  have hOrder := hParticle σ hσ I cost hWindow cal p hp
  have hMaps := sharpTrueEnergy_registered F plan o hw hp hOrder
  exact ⟨hMaps, hMaps, hOrder⟩

end QG.Scalar.Dynamics.Radiation
