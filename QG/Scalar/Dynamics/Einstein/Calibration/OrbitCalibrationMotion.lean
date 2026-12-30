import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDerivative
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCurve
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadControl

/-! The classical centre equation and the graph defect consumed by
the signed perturbation argument. The time parameter ends at -1, so
the Stone group runs for +ℏ⁻¹. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open scoped Classical ContDiff
set_option maxRecDepth 8192

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

/-- Scalar at the retained radii in the common L² units, before
choosing a curve, its derivative or a quantum input. -/
def orbitCalibrationHamiltonian (W : Windows) (first i : ℕ) (F : Table c)
    (l : ℝ) : Amp → ℝ :=
  ∑ d ∈ orbitCalibrationBank W first i l,
    let j := W.stage (2^d)
    let w := orbitCalibrationLeg c d j
    let b := fun f => orbitCalibrationSymbol j (fun u => newtonReading f l (2^d) (w u))
    let a := orbitCalibrationValues (F j) l (2^d)
    ((2:ℝ)^d/l)^2 • (fun f => (b f)^2 * a f)

/-- The amplitude Hamiltonian equation. The real variational identity
fixes the velocity, including its factor of ℏ and sign. -/
structure OrbitCalibrationMotion (c : Constants) (l : ℝ) (τ : Amp → ℝ)
    (y g : ℝ → Amp) : Prop where
  valid : ∀ s ∈ uIcc 0 (-1:ℝ), Amplitude (g s)
  weighted : ∀ s ∈ uIcc 0 (-1:ℝ), ∀ k, Amplitude (weightAmp (labelWeight k) (g s))
  variation : ∀ s ∈ uIcc 0 (-1:ℝ), ∀ h : Amp, Amplitude h →
    (∀ k, Amplitude (weightAmp (labelWeight k) h)) →
    HasDerivAt (fun r : ℝ => τ (toAmp c (y s) + r • h)) (-2 * (pairAmp (g s) h).im) 0
  velocity : ContinuousOn (fun s => ampLp (((-1/c.hbar:ℝ)*l) • g s)) (uIcc 0 (-1:ℝ))
  derivative : ∀ s ∈ uIcc 0 (-1:ℝ), HasDerivAt (fun u => ampLp (broadLabel c l y u))
    (ampLp (((-1/c.hbar:ℝ)*l) • g s)) s
  moment : ∀ s ∈ uIcc 0 (-1:ℝ), HasDerivAt
    (fun u => ampLp (weightAmp (labelWeight 1) (broadLabel c l y u - broadLabel c l y s)))
    (ampLp (weightAmp (labelWeight 1) (((-1/c.hbar:ℝ)*l) • g s))) s

/-- The actual Hamiltonian output after subtraction of its first three
orders. The approximating joint column may depend on the desired
precision, while the coefficients are fixed before that choice. -/
def OrbitCalibrationDefect (cal : Calibration c W start D first F) (i : ℕ)
    (L : ℕ → ℝ) (y : ℕ → ℝ → Amp) (τ : ℕ → Amp → ℝ) (B Q : ℕ → ℝ → EndJ) : Prop :=
  ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 (-1:ℝ)) →
  ∀ v : ℕ → Core, JointColumn Jc L (fun n => (v n).val) →
    ∃ x : ℕ → completedHilbert.E,
      (∀ᶠ n in atTop,
        let V := pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
        Graph (cal.colour i).spectrum.operator (V (v n).val) (V (x n))) ∧
      BroadApproxColumn Jc L (fun n => (L n : ℂ) • (x n -
        orbitCalibrationLeading (L n) (τ n (toAmp c (y n (s n)))) (B n (s n)) (Q n (s n)) (v n)))

end QG.Scalar.Dynamics.Einstein
