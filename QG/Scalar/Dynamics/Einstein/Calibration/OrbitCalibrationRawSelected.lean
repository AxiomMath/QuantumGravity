import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTerms

/-! The energy compression gives the graph and form prices, and
the measured row gives the exact action behind the physical gate. -/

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
open private gate_norm_le from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDyadPrice

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core
variable {K : ℕ → OrbitCalibrationTerms c}

theorem orbit_calibration_raw_selected
    (hL : Tendsto L atTop atTop)
    (paid : OrbitCalibrationPaid F W L d)
    (hData : ∀ᶠ n in atTop, OrbitCalibrationData W start D first F I (L n) (d n) (y n) (K n))
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hc : ∀ᶠ n in atTop, OrbitCalibrationCurve c I (y n)) :
    let j (n : ℕ) := W.stage ((2:ℝ)^(d n))
    let t n := orbitCalibrationValues (F (j n)) (L n) (2^(d n))
    let P n := (K n).rawPoly (L n)
    HighExpansion c I L y (fun n => (K n).T) t (fun n => (K n).A 1) (fun n => (K n).A 2) ∧
      (∀ᶠ n in atTop, BroadRegular Jc I 10 (P n)) ∧
      HighOrder c I L 3 (fun n s =>
        let e : ℂ := ((L n)⁻¹ : ℝ)
        P n s - ((t n (toAmp c (y n s)):ℂ) • 1 + e • (K n).A 1 s + e^2 • (K n).A 2 s)) ∧
      HighOrder c I L 0 P := by
  intro j t P
  refine orbit_calibration_raw_expansion (r := fun n => orbitCalibrationRadius c (j n) (d n))
    (a := 1) (B := fun n => orbitCalibrationRawPrice F (j n)) hL
    (fun n => orbitCalibrationRawPrice.one F (j n)) paid.raw ?_ (fun n => (K n).A) ?_
  · filter_upwards [hd,hc,hL.eventually_ge_atTop 1] with n hd' hc' hl s _
    exact orbit_calibration_edge hl hd' (hc'.energy s).2.2
  · exact hData.mono fun _ hn => hn.1

theorem orbit_calibration_action
    (hL : Tendsto L atTop atTop)
    (paid : OrbitCalibrationPaid F W L d)
    (hData : ∀ᶠ n in atTop, OrbitCalibrationData W start D first F I (L n) (d n) (y n) (K n)) (s : ℕ → ℝ) :
    ∀ᶠ n in atTop,
      let V := (completedSectors.displacement (L n • toAmp c (y n (s n)))).trans
        (completedSectors.scaling (L n))
      let G : Op completedHilbert := gate (base c) W start D (d n)
      ‖G‖ ≤ L n ∧ ‖(K n).Z‖ ≤ L n ∧
        ∀ u : Core, G ((K n).Z (V u.val)) = G (V ((K n).rawPoly (L n) (s n) u).val) := by
  filter_upwards [hData,paid.gate 1 one_pos,high_log_price hL (paid.raw 0) one_pos]
    with n hn hGate hPrice
  obtain ⟨_,hZ,_,hAct,_⟩ := hn
  rw [zero_add,Real.rpow_one,abs_of_nonneg (by positivity)] at hGate
  rw [Real.rpow_one] at hPrice
  let j := W.stage ((2:ℝ)^(d n))
  have hRaw := (high_raw_price c (orbitCalibrationRawPrice F j)
    (orbitCalibrationRawPrice.one F j) 0).choose_spec.1
  exact ⟨(gate_norm_le (base c) W start D (d n)).trans hGate,hZ.trans (hRaw.trans hPrice),hAct (s n)⟩

end QG.Scalar.Dynamics.Einstein
