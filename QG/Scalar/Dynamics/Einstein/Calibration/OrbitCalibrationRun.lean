import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationWhole
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDefect
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVariation
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTransport
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleReadings
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! `sp:II:dy:cal-transport`. The actual signed colour evolution on arbitrary joint
columns, with the classical equation as input. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Witness QG.Approximation QG.Scalar.Integration
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L : ℕ → ℝ} {y g : ℕ → ℝ → Amp} {p r z : ℕ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Ical" => uIcc 0 (-1:ℝ)

def OrbitCalibrationArc (W : Windows) (first i : ℕ) (F : Table c)
    (L : ℕ → ℝ) (p r : ℕ → Amp) : Prop :=
  ∃ y g : ℕ → ℝ → Amp, OrbitCalibrationTrack c Ical L y ∧
    (∀ᶠ n in atTop, OrbitCalibrationMotion c (L n) (orbitCalibrationHamiltonian W first i F (L n))
      (y n) (g n)) ∧ ∀ᶠ n in atTop, y n 0 = p n ∧ y n (-1) = r n

theorem orbit_calibration_run (cal : Calibration c W start D first F) (i : ℕ)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop) (arc : OrbitCalibrationArc W first i F L p r) :
    OrbitCalibrationTransfer c L ((cal.colour i).run c.hbar⁻¹) p r := by
  obtain ⟨y,g,hTrack,hMotion,he⟩ := arc
  obtain ⟨B,Q,P,hJet⟩ := orbit_calibration_whole cal i hD hLarge hw hRate hL hTrack
  obtain ⟨θ,hθ,V,hV⟩ := orbit_calibration_variation cal i hL hTrack.curve hMotion hJet.scalar
    (by
      filter_upwards [hJet.line,hMotion] with n hLine hm s hs
      obtain ⟨u,C,hu⟩ := hLine s hs
      exact ⟨C,orbit_calibration_direction hu (hm.valid s hs) (hm.weighted s hs)
        (hm.variation s hs)⟩)
    hJet.form (orbit_calibration_defect cal i hD hLarge hL hTrack hJet)
  exact orbit_calibration_transport cal i hL hθ he hV

theorem orbit_calibration_approx (cal : Calibration c W start D first F)
    (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop) (arc₀ : OrbitCalibrationArc W first 0 F L p r)
    (arc₁ : OrbitCalibrationArc W first 1 F L r z)
    {r₀ cap horizon : ℝ} (A : RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (Y : FactorFamily (elementaryBoundary c))
    (q : CutPlan Y.finalLaws axes m) (o : OperatingData completedHilbert)
    (hf : Y.particle.map = cal.particle.map) :
    CalibrationApprox (A.factors Y q o) completedSectors L p z := by
  have h := orbit_calibration_particle_transport cal hL
    (orbit_calibration_run cal 0 hD hLarge hw hRate hL arc₀)
    (orbit_calibration_run cal 1 hD hLarge hw hRate hL arc₁)
  rw [← hf] at h
  exact h

end QG.Scalar.Dynamics.Einstein
