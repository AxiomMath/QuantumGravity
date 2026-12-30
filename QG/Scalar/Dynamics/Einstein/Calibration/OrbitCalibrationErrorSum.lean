import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalError
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTails

/-! The full derivative error vanishes on moving weighted tests. The geometric price
controls both tails uniformly in the stage. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Scattering Scattering.ParticleCalibration
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {w : ℕ → ℝ} {hw : ∀ j, 0 < w j} {c : Constants}
    {W : Windows} {first i : ℕ} {start D : ℝ} {F : Table c} {L : ℕ → ℝ}

theorem OrbitWidths.sum_error (h : OrbitWidths c hw) (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    {x z : ℕ → Amp} (hx : ∀ n, Amplitude (x n)) (hx₂ : ∀ n, X 2 (x n))
    {a : ↥screenSpace} (hX : Tendsto (fun n => orbitPoint (hx n)) atTop (𝓝 a))
    {r : ℝ} (hr : ∀ n, xNorm 2 (x n) ≤ r)
    (hz : ∀ n, Amplitude (z n)) {A : ℝ} (hZ : ∀ n, normAmp (z n) ≤ A)
    (ht : ∀ n, Amplitude (weightAmp (fun k => ‖k‖) (z n)))
    (hT : ∀ n, ‖orbitPoint (ht n)‖ ≤ A) :
    Tendsto (fun n => ∑ d ∈ orbitCalibrationBank W first i (L n),
      orbitRowError W c hw (hl n) (orbitPoint (hx n)) (orbitPoint (ht n)) d) atTop (𝓝 0) := by
  obtain ⟨K,hK,hBound⟩ := orbit_dyad_error_geometric c
  let e (n : ℕ) := orbitRowError W c hw (hl n) (orbitPoint (hx n)) (orbitPoint (ht n))
  have hr₀ : 0 ≤ r := (xNorm_nonneg _ _).trans (hr 0)
  have hA : 0 ≤ A := (norm_nonneg _).trans (hT 0)
  have hDom (n d : ℕ) : |e n d| ≤ K * A * r * r * orbitGeometricPrice (L n / (2:ℝ)^d) := by
    have hPrice := orbit_geometric_price_nonneg (L n / (2:ℝ)^d)
    have h₀ := (amplitude_norm_of_order (hx₂ n)).2.trans (hr n)
    have h₁ := hBound (W.stage (2^d)) (hw (W.stage (2^d)))
      (div_pos (hl n) (by positivity : 0 < (2:ℝ)^d)) (hx n) (hx₂ n) (hz n) (ht n)
    have h₂ := mul_le_mul_of_nonneg_left (hZ n) (mul_nonneg hK hPrice)
    have h₃ := mul_le_mul h₂ h₀ (Real.sqrt_nonneg _) (by positivity)
    exact h₁.trans ((mul_le_mul h₃ (hr n) (xNorm_nonneg _ _) (by positivity)).trans_eq (by ring))
  have hSum := orbit_dyadic_error_tendsto (fun n => orbitCalibrationBank W first i (L n))
    L e hl (.of_forall fun n d _ => hDom n d) (h.local_error cal hL hl hX hT)
  exact squeeze_zero_norm (fun n => by
    rw [Real.norm_eq_abs]
    exact Finset.abs_sum_le_sum_abs _ _) hSum

end QG.Scalar.Dynamics.Einstein
