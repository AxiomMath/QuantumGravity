import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelCircle
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! A polynomial bound on the inverse of the coherent coefficient at
its Poisson mode, with the vacuum included. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Oscillator
open private anglePhase anglePhase_norm from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel

set_option autoImplicit false

theorem levelAmplitude_sq (n k : ℕ) :
    levelAmplitude n k ^ 2 = Real.exp (-(n : ℝ)) * (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have he : Real.exp (-(n : ℝ) / 2) ^ 2 = Real.exp (-(n : ℝ)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [levelAmplitude, div_pow, mul_pow, he, ← pow_mul, mul_comm k 2, pow_mul,
    Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ)), Real.sq_sqrt (by positivity : 0 ≤ (k.factorial : ℝ))]

/-- The vacuum and all higher radii satisfy a single linear bound. -/
theorem levelRadius_le (n : ℕ) : Real.sqrt (2 * (n : ℝ)) ≤ 1 + (n : ℝ) := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (n : ℝ)]

private theorem levelAmplitude_inv_sq_le (n : ℕ) :
    ((levelAmplitude n n)⁻¹) ^ 2 ≤ max 1 (Stirling.stirlingSeq 1) * (1 + (n : ℝ)) := by
  cases n with
  | zero =>
    simp [levelAmplitude]
  | succ n =>
    let m : ℕ := n + 1
    change ((levelAmplitude m m)⁻¹) ^ 2 ≤ max 1 (Stirling.stirlingSeq 1) * (1 + (m : ℝ))
    let p := ((m : ℝ) / Real.exp 1) ^ m
    have hp : 0 < p := by dsimp [p, m]; positivity
    have hr : 0 < Real.sqrt (2 * (m : ℝ)) := by dsimp [m]; positivity
    have hRate : p = Real.exp (-(m : ℝ)) * (m : ℝ) ^ m := by
      dsimp only [p]
      rw [div_pow, ← Real.exp_nat_mul, Real.exp_neg, div_eq_mul_inv, mul_comm]
      simp only [mul_one]
    have hMode : ((levelAmplitude m m)⁻¹) ^ 2 = Stirling.stirlingSeq m * Real.sqrt (2 * (m : ℝ)) := by
      rw [inv_pow, levelAmplitude_sq, inv_div, ← hRate, Stirling.stirlingSeq]
      change (m.factorial : ℝ) / p = (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * p) * _
      field_simp
    have hStirling : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 :=
      Stirling.stirlingSeq'_antitone (Nat.zero_le n)
    rw [hMode]
    exact mul_le_mul (hStirling.trans (le_max_right _ _)) (levelRadius_le m) hr.le
      (zero_le_one.trans (le_max_left _ _))

private theorem levelAmplitude_inv_le (n : ℕ) :
    (levelAmplitude n n)⁻¹ ≤ max 1 (Stirling.stirlingSeq 1) * (1 + (n : ℝ)) := by
  have h : (1 : ℝ) ≤ max 1 (Stirling.stirlingSeq 1) * (1 + (n : ℝ)) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  refine (sq_le_sq₀ (inv_nonneg.mpr (levelAmplitude_diagonal_pos n).le)
    (zero_le_one.trans h)).mp ((levelAmplitude_inv_sq_le n).trans ?_)
  exact le_self_pow₀ h (by decide)

/-- Fourier normalization for the ordinary occupation n, using the inverse
of its exact diagonal coherent amplitude and Lebesgue interval length. -/
def levelCoeff (n : ℕ) (t : ℝ) : ℂ :=
  (((2 * Real.pi)⁻¹ * (levelAmplitude n n)⁻¹ : ℝ) : ℂ) * anglePhase (-(n : ℝ) * t)

theorem levelCoeff_continuous (n : ℕ) : Continuous (levelCoeff n) := by
  unfold levelCoeff anglePhase
  fun_prop

/-- Both the phase-space path and scalar coefficient have at most linear
growth in the selected level, uniformly over the reference resolution. -/
theorem levelCircle_uniform_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : Resolution 1 0) (n : ℕ) (t : ℝ),
      ‖levelPath B n t‖ ≤ K * (1 + (n : ℝ)) ∧ ‖levelCoeff n t‖ ≤ K * (1 + (n : ℝ)) := by
  let K := max 1 ((2 * Real.pi)⁻¹ * max 1 (Stirling.stirlingSeq 1))
  have hK : (1 : ℝ) ≤ K := le_max_left _ _
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  refine ⟨K, zero_lt_one.trans_le hK, fun B n t => ⟨?_, ?_⟩⟩
  · rw [levelPath_norm]
    refine (levelRadius_le n).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (show 0 ≤ 1 + (n : ℝ) by positivity)
  · rw [levelCoeff, norm_mul, anglePhase_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hp.le)
        (inv_nonneg.mpr (levelAmplitude_diagonal_pos n).le))]
    exact (mul_le_mul_of_nonneg_left (levelAmplitude_inv_le n) (inv_nonneg.mpr hp.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end QG.Scalar.Measurements.Laboratory
