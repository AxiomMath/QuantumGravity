import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGate
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationColumn

/-! Taylor errors across both physical calibration gates. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {I : Set ℝ} {y : ℕ → ℝ → Amp} {d : ℕ → ℕ}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- Approximate both gates, using the exact middle action followed by the
left gate on the corrected joint column. -/
theorem orbit_calibration_sandwich (hL : Tendsto L atTop atTop)
    (cal : Calibration c W start D first F) (i : ℕ) (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hs : ∀ᶠ n in atTop, s n ∈ I) (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hx : OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n))))
    {k : ℕ} {P U : ℕ → ℝ → EndJ}
    (hApprox : OrbitReadApprox c I L y
      (fun n => orbitCalibrationRead c (d n) (W.stage (2^(d n)))) k P)
    (v : ℕ → Core) (hv : JointColumn J L (fun n => (v n).val))
    (hP : HighOrder c I L 0 P) (hU : HighOrder c I L 0 U) (Z : ℕ → Op completedHilbert)
    (hRaw : ∀ᶠ n in atTop,
      let V := (completedSectors.displacement (L n • toAmp c (y n (s n)))).trans
        (completedSectors.scaling (L n))
      let G : Op completedHilbert := gate (base c) W start D (d n)
      ‖G‖ ≤ L n ∧ ‖Z n‖ ≤ L n ∧
        ∀ u : Core, G (Z n (V u.val)) = G (V (U n (s n) u).val))
    {p : ℝ} (hp : 0 < p) (hOrder : p+6 ≤ (k:ℝ)) :
    ∀ᶠ n in atTop,
      let V := (completedSectors.displacement (L n • toAmp c (y n (s n)))).trans
        (completedSectors.scaling (L n))
      let G : Op completedHilbert := gate (base c) W start D (d n)
      ‖(G * Z n * G) (V (v n).val) - V ((P n (s n) * U n (s n) * P n (s n)) (v n)).val‖ ≤ (L n)^(-p) := by
  let wP (n : ℕ) : Core := P n (s n) (v n)
  let wU (n : ℕ) : Core := U n (s n) (wP n)
  have hwP : JointColumn J L (fun n => (wP n).val) := orbit_calibration_column hP hs hL hv
  have hwU : JointColumn J L (fun n => (wU n).val) := orbit_calibration_column hU hs hL hwP
  have hRight := orbit_calibration_gate hL cal i hD hLarge hs hd hx hApprox v hv
    (p := p+3) (by positivity) (by linarith only [hOrder])
  have hLeft := orbit_calibration_gate hL cal i hD hLarge hs hd hx hApprox wU hwU
    (p := p+1) (by positivity) (by linarith only [hOrder])
  filter_upwards [hRight, hLeft, hRaw, hL.eventually_ge_atTop 2] with n hRight hLeft hRaw hl
  intro V G
  obtain ⟨hG, hZ, hExact⟩ := hRaw
  have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 2).trans_le hl
  let u := V (v n).val
  let e := G u - V (wP n).val
  have he : ‖e‖ ≤ (L n)^(-(p+3)) := hRight
  have hAction : G (Z n (V (wP n).val)) = G (V (wU n).val) := hExact (wP n)
  have hNorm : ‖G * Z n‖ ≤ (L n)^2 := by
    rw [pow_two]
    exact (norm_mul_le G (Z n)).trans (mul_le_mul hG hZ (norm_nonneg _) hl₀.le)
  have hFirst : ‖(G * Z n * G) u - G (V (wU n).val)‖ ≤ (L n)^(-(p+1)) := by
    calc
      _ = ‖(G * Z n) e‖ := by
        rw [← hAction]
        change ‖(G * Z n) (G u) - (G * Z n) (V (wP n).val)‖ =
          ‖(G * Z n) (G u - V (wP n).val)‖
        rw [map_sub]
      _ ≤ (L n)^2 * (L n)^(-(p+3)) :=
        ((G * Z n).le_of_opNorm_le hNorm e).trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
      _ = _ := by
        rw [← Real.rpow_two, ← Real.rpow_add hl₀]
        congr 1
        ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G (V (wU n).val)) _).trans
    ((add_le_add hFirst hLeft).trans (broadVacuum_error_sum hl))

end QG.Scalar.Dynamics.Einstein
