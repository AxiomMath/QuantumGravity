import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMotion
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationQuadratic
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOrder
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDirection
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareSubsequence
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

/-! The coefficient and column estimates used in the whole-colour
comparison. T acts in physical units. The polynomial and its first
three coefficients are in units of L². -/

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

theorem OrbitCalibrationPoint.subseq {x : ℕ → Amp} (h : OrbitCalibrationPoint c L x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    OrbitCalibrationPoint c (L ∘ φ) (x ∘ φ) := by
  obtain ⟨η,hη,hLow⟩ := h.positive
  exact ⟨h.entry.subseq hφ,⟨η,hη,hφ.eventually hLow⟩,hφ.eventually h.cap⟩

variable (c) in
structure OrbitCalibrationJet (I : Set ℝ) (L : ℕ → ℝ) (y : ℕ → ℝ → Amp)
    (T : ℕ → Op completedHilbert) (τ : ℕ → Amp → ℝ) (B Q : ℕ → ℝ → EndJ)
    (P : ℕ → ℕ → ℝ → EndJ) (loss : ℕ) : Prop where
  scalar : ∀ᶠ n in atTop, ContinuousOn (fun s => τ n (toAmp c (y n s))) I
  line : ∀ᶠ n in atTop, ∀ s ∈ I, ∃ g C,
    NewtonJetLine completedSectors (toAmp c (y n s)) (τ n) g (B n s) C
  form : HighQuadratic c I L Q
  order : ∀ k ≥ 3, HighOrder c I L 3 (fun n s =>
    let e : ℂ := ((L n)⁻¹ : ℝ)
    P n k s - ((τ n (toAmp c (y n s)):ℂ) • 1 + e • B n s + e^2 • Q n s))
  compare : ∀ s : ℕ → ℝ, (∀ n, s n ∈ I) →
    OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n))) →
    ∀ v : ℕ → Core, JointColumn Jc L (fun n => (v n).val) →
    ∀ p > (0:ℝ), ∀ k : ℕ, p + loss ≤ (k:ℝ) → ∀ᶠ n in atTop,
      let V : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) (s n))
      ‖T n (V (v n).val) - (L n:ℂ)^2 • V (P n k (s n) (v n)).val‖ ≤ (L n)^(-p)

end QG.Scalar.Dynamics.Einstein
