import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOuterTest
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded pointwise errors vanish when averaged against a moving exterior pair. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

local notation "E" => (screenSpace : Type)

/-- The integrated exterior pairing against a bounded position error tends
to zero with that error. Only the first amplitude is allowed to move. -/
theorem orbit_outer_average_error (j : ℕ) (x : E) (v : ℕ → E) {R : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ R) (g : ℕ → Space3 → ℝ)
    (hMeas : ∀ n, AEStronglyMeasurable (g n) volume) {B : ℝ}
    (hBound : ∀ n p, |g n p| ≤ B) (hLim : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, orbitOuterSum j (frameRep (v n)) (frameRep x) p * g n p) atTop (𝓝 0) := by
  let M := orbitOuterSum j (frameRep x) (frameRep x)
  let Q (n : ℕ) (p : Space3) := M p * (g n p) ^ 2
  have hM := orbit_outer_sum_integrable j (screen_valid x) (screen_valid x)
  have hM₀ (p : Space3) : 0 ≤ M p := orbit_outer_sum_nonneg j (frameRep x) p
  have hQM (n : ℕ) : AEStronglyMeasurable (Q n) volume :=
    hM.aestronglyMeasurable.mul ((hMeas n).pow 2)
  have hQBound (n : ℕ) (p : Space3) : ‖Q n p‖ ≤ M p * B ^ 2 := by
    change ‖M p * (g n p) ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hM₀ p) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (hM₀ p)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g n p)) (hBound n p) 2
  have hQ : Tendsto (fun n => ∫ p, Q n p) atTop (𝓝 0) := by
    have hLimQ (p : Space3) : Tendsto (fun n => Q n p) atTop (𝓝 ((fun _ => (0 : ℝ)) p)) := by
      simpa only [Q, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
        ((hLim p).pow 2).const_mul (M p)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun p => M p * B ^ 2) hQM
        (hM.mul_const _) (fun n => ae_of_all _ (hQBound n)) (ae_of_all _ hLimQ)
  have hSqrt : Tendsto (fun n => R * Real.sqrt (∫ p, Q n p)) atTop (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hQ).const_mul R
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using h
  refine squeeze_zero_norm (fun n => ?_) hSqrt
  have hTest := (orbit_outer_sum_test_bound j (screen_valid (v n)) (screen_valid x) (hMeas n)
    (ae_of_all _ (hBound n))).2
  calc
    _ ≤ ∫ p, ‖orbitOuterSum j (frameRep (v n)) (frameRep x) p * g n p‖ :=
      norm_integral_le_integral_norm _
    _ ≤ normAmp (frameRep (v n)) * Real.sqrt (∫ p, Q n p) := by
      simpa only [norm_mul, Real.norm_eq_abs] using hTest
    _ ≤ _ := by
      rw [orbit_screen_norm]
      exact mul_le_mul_of_nonneg_right (hv n) (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein
