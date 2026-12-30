import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPoint
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationReadExpansion
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! Approximation of the sharp calibration gate on a joint core column. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {I : Set ℝ} {y : ℕ → ℝ → Amp} {d : ℕ → ℕ}
local notation "J" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core

/-- The reading polynomial approximates the actual gate on a moving
bank index at any inverse power with three orders to spare. -/
theorem orbit_calibration_gate (hL : Tendsto L atTop atTop)
    (cal : Calibration c W start D first F) (i : ℕ) (hD : 0 < D) (hLarge : 4*c.hbar ≤ D^2)
    (hs : ∀ᶠ n in atTop, s n ∈ I) (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hx : OrbitCalibrationPoint c L (fun n => toAmp c (y n (s n))))
    {k : ℕ} {P : ℕ → ℝ → EndJ}
    (hApprox : OrbitReadApprox c I L y
      (fun n => orbitCalibrationRead c (d n) (W.stage (2^(d n)))) k P)
    (v : ℕ → Core) (hv : JointColumn J L (fun n => (v n).val))
    {p : ℝ} (hp : 0 < p) (hOrder : p+3 ≤ (k:ℝ)) :
    ∀ᶠ n in atTop,
      let V := (completedSectors.displacement (L n • toAmp c (y n (s n)))).trans
        (completedSectors.scaling (L n))
      let G : Op completedHilbert := gate (base c) W start D (d n)
      ‖G (V (v n).val) - V (P n (s n) (v n)).val‖ ≤ (L n)^(-p) := by
  have hGate := hx.read cal i hD hLarge hL hv (p := p+1) (by positivity)
  have hRead := hApprox id tendsto_id s hs (fun _ => 1) L v (broad_joint_inputs c hL hv) 1 one_pos
  filter_upwards [hGate, hRead, hd, hL.eventually_ge_atTop 2] with n hGate hRead hd hl
  intro V G
  have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 2).trans_le hl
  let f := toAmp c (y n (s n))
  have hf : Amplitude f := hx.entry.input.valid n
  have hRound := toAmp_toEnergy c f
  have hDisp := completedSectors.displacement_congr
    (line_valid ((amplitude_congr hRound).mpr hf) (L n)) (line_valid hf (L n))
    (hRound.const_smul (L n))
  have hFrame : pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (toEnergy c f)) = V := by
    change (completedSectors.displacement (L n • toAmp c (toEnergy c f))).trans
      (completedSectors.scaling (L n)) = V
    rw [hDisp]
  let u := V (v n).val
  let T := orbitCalibrationRead c (d n) (W.stage (2^(d n)))
  have hSharp : ‖G u - T u‖ ≤ (L n)^(-(p+1)) := by
    have h := hGate (d n) hd
    change ‖G
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (toEnergy c f)) (v n).val) -
      T (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (toEnergy c f)) (v n).val)‖ ≤ _ at h
    rw [hFrame] at h
    exact h
  have hTaylor : ‖T u - V (P n (s n) (v n)).val‖ ≤ L n * ((L n)⁻¹)^k * L n := by
    have hActualFrame : pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n (s n))) = V := rfl
    simpa only [id_eq, hActualFrame, Real.rpow_one, Real.sqrt_one, mul_one, T, u] using hRead
  have hPrice : L n * ((L n)⁻¹)^k * L n ≤ (L n)^(-(p+1)) := by
    calc
      _ = (L n)^((1:ℝ) + -(k:ℝ) + 1) := by
        rw [Real.rpow_add hl₀, Real.rpow_add hl₀, Real.rpow_one,
          Real.rpow_neg hl₀.le, Real.rpow_natCast, inv_pow]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ((by norm_num : (1:ℝ) ≤ 2).trans hl)
        (by linarith only [hOrder])
  exact (norm_sub_le_norm_sub_add_norm_sub _ (T u) _).trans
    ((add_le_add hSharp (hTaylor.trans hPrice)).trans (broadVacuum_error_sum hl))

end QG.Scalar.Dynamics.Einstein
