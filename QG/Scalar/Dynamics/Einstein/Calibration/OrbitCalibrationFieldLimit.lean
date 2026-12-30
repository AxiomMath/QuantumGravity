import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationErrorSum
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationVelocityBudget
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamilyPrice

/-! Convergence of a physical signed colour to its own masked vector,
for a convergent moving centre in the screen and an order-two cap. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Scattering Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}
    {W : Windows} {first i : ℕ} {start D : ℝ} {L : ℕ → ℝ}

set_option backward.isDefEq.respectTransparency false in
theorem OrbitWidths.field_limit (h : OrbitWidths c hw)
    (cal : Calibration c W start D first (einsteinTable c w hw))
    (i : ℕ) (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {x : ℕ → Amp} (hx : ∀ n, Amplitude (x n)) (hx₂ : ∀ n, X 2 (x n))
    {a : ↥screenSpace} (hX : Tendsto (fun n => orbitPoint (hx n)) atTop (𝓝 a))
    {r : ℝ} (hr : ∀ n, xNorm 2 (x n) ≤ r) :
    Tendsto (fun n => normAmp ((OrbitBank.row W first i hw hl n).field c (orbitPoint (hx n)) -
      orbitCorrection c (OrbitMask.bank W first i (hl n)) (x n))) atTop (𝓝 0) := by
  let S := OrbitBank.row W first i hw hl
  let M n := OrbitMask.bank W first i (hl n)
  let err n := (S n).field c (orbitPoint (hx n)) - orbitCorrection c (M n) (x n)
  obtain ⟨A,_,hBudget⟩ := orbit_velocity_budget c r
  choose z hz hZ hTest using fun n => hBudget (S n) (M n) (hx n) (hx₂ n) (hr n)
  choose ht hT hEq using hTest
  have hSum := h.sum_error (i := i) cal hL hl hx hx₂ hX hr hz hZ ht hT
  have hSquare : Tendsto (fun n => 2 * normAmp (err n) ^ 2) atTop (𝓝 0) := by
    apply hSum.congr
    intro n
    exact ((S n).error_sum c (hx n) (hx₂ n) (hz n) (ht n)).symm.trans (hEq n)
  have hHalf := hSquare.div_const 2
  rw [zero_div] at hHalf
  have hNorm := (Real.continuous_sqrt.tendsto _).comp hHalf
  rw [Real.sqrt_zero] at hNorm
  apply hNorm.congr
  intro n
  change Real.sqrt (2 * normAmp (err n)^2 / 2) = normAmp (err n)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.sqrt_sq (show 0 ≤ normAmp (err n) from Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein
