import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRegisteredPower
import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration

/-! Same-order control of the two spectral identifications, with the
particle threshold chosen before the radial windows. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Witness Boson QG.Approximation QG.Spectral
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open Scattering.RadialRegistration (base Calibrated)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- One stage cost pays for both traversals of the same signed particle
map at every real nonnegative order, uniformly over the full graph. -/
theorem sharpTrueEnergy_paid_particle (c : Constants) (size : ℕ → ℝ)
    (hSize : ∀ j, 0 < size j) :
    ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
      ∀ (cap : ℝ), 0 ≤ cap → ∀ {W : Windows} {start : ℝ} {first : ℕ}
        (I : ScheduleInputs) (cost : ℕ → ℝ),
        WindowTests I (einsteinEnergyStageCost c r₀ cost) W first →
        ∀ (P : Calibration c W start cap first (einsteinTable c size hSize))
          (p : ℝ), 0 ≤ p →
          let E := (base c).F.energy
          PowerOrderOn E P.particle.map univ p p ∧
            PowerOrderOn E P.particle.map.symm univ p p := by
  obtain ⟨C, _, hCal⟩ := einsteinParticle_registered_power c
  obtain ⟨r₀, hr₀, hPower⟩ := hCal size hSize
  refine ⟨r₀, hr₀, fun cap hCap W start first I cost hWindow P p hp => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge p
  let n := k + 1
  have hn : 0 < n := Nat.succ_pos k
  have hpn : p ≤ (n : ℝ) := hk.trans (Nat.cast_le.mpr (Nat.le_succ k))
  let G := (2 : ℝ)^p * (1 + Real.exp ((9 * C cap * 4^n) * |c.hbar⁻¹|))
  obtain ⟨_, h⟩ := hPower cap hCap I cost hWindow P hn hp hpn
  exact ⟨⟨G^2, sq_nonneg _, fun _ _ _ hy => (h hy).1⟩,
    ⟨G^2, sq_nonneg _, fun _ _ _ hy => (h hy).2⟩⟩

/-- The assigned energy map applies the inverse particle map and then
the radial product. Its inverse applies the two opposite traversals. -/
theorem sharpTrueEnergy_registered {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {packets : Packets (finalCut F plan o)} {A : CollisionData} {W : Windows} {start : ℝ}
    (radial : Calibrated packets A (registeredFactors F plan o) W start)
    {p : ℝ} (hp : 0 ≤ p)
    (particle : let E := (elementaryBoundary c).boundary.fock.energy
      PowerOrderOn E F.particle.map univ p p ∧ PowerOrderOn E F.particle.map.symm univ p p) :
    let x := finalCut F plan o
    PowerOrderOn x.F.energy x.energyMap univ p p ∧
      PowerOrderOn x.F.energy x.energyMap.symm univ p p := by
  let x := finalCut F plan o
  let f := registeredFactors F plan o
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plan o f rfl rfl).1.2.2
  obtain ⟨R, hR⟩ := radial.radial
  obtain ⟨hFwd, hRev⟩ := registeredRadialProduct_power F plan o R (hR false) hp
  change PowerOrderOn x.F.energy x.energyMap univ p p ∧
    PowerOrderOn x.F.energy x.energyMap.symm univ p p
  rw [hAssigned.1, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_symm]
  exact ⟨powerOrder_trans particle.2 hFwd, powerOrder_trans hRev particle.1⟩

end QG.Scalar.Dynamics.Radiation
