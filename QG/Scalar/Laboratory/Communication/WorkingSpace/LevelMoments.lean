import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelRise

/-! Uniform weighted moments for the coherent circles and finite Gaussian
moments for the vacuum projection. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator
open private gaussian_moment from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorSwapComparison

theorem levelCircle_weighted_integrable (B : Resolution 1 0) (n m : ℕ) :
    IntegrableOn (fun t => ‖levelCoeff n t‖ * (1 + ‖levelPath B n t‖) ^ m)
      (Icc (0 : ℝ) (2 * Real.pi)) :=
  ((levelCoeff_continuous n).norm.mul
    ((continuous_const.add (levelPath_continuous B n).norm).pow m)).integrableOn_Icc

/-- Each absolute moment is bounded by a polynomial of degree m+1
uniformly over all one-mode resolutions and levels. -/
theorem levelCircle_weighted_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Resolution 1 0) (n : ℕ),
      (∫ t in Icc (0 : ℝ) (2 * Real.pi), ‖levelCoeff n t‖ * (1 + ‖levelPath B n t‖) ^ m) ≤
        C * (1 + (n : ℝ)) ^ (m + 1) := by
  obtain ⟨K, hK, hUniform⟩ := levelCircle_uniform_bound
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨(2 * Real.pi) * (K * 2 ^ m), by positivity, fun B n => ?_⟩
  have hPoint (t : ℝ) :
      ‖levelCoeff n t‖ * (1 + ‖levelPath B n t‖) ^ m ≤
        (K * 2 ^ m) * (1 + (n : ℝ)) ^ (m + 1) := by
    have hPath : 1 + ‖levelPath B n t‖ ≤ 2 * (1 + (n : ℝ)) := by
      rw [levelPath_norm]
      linarith only [levelRadius_le n, Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ (K * (1 + (n : ℝ))) * (2 * (1 + (n : ℝ))) ^ m :=
        mul_le_mul (hUniform B n t).2 (pow_le_pow_left₀ (by positivity) hPath m)
          (by positivity) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  refine (setIntegral_mono_on (levelCircle_weighted_integrable B n m)
    continuous_const.integrableOn_Icc measurableSet_Icc (fun t _ => hPoint t)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hp.le, sub_zero]
  ring

theorem gaussianWeight_weighted_integrable (d m : ℕ) :
    Integrable (fun z : PhaseSpace d => weightG 1 z * (1 + ‖z‖) ^ m) :=
  gaussian_moment m

theorem gaussianVacuum_weighted_integrable (d m : ℕ) :
    Integrable (fun z : PhaseSpace d => ‖gaussianVacuumCoeff d z‖ * (1 + ‖z‖) ^ m) := by
  have hWeight (z : PhaseSpace d) : ‖(weightG 1 z : ℂ)‖ = weightG 1 z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (weightG_pos 1 z).le]
  simpa only [gaussianVacuumCoeff, norm_mul, hWeight, mul_assoc] using
    (gaussianWeight_weighted_integrable d m).const_mul ‖(gVolume 1 d)⁻¹‖

end QG.Scalar.Measurements.Laboratory
