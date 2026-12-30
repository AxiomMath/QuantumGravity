import QG.Canonical.CellRegion

/-! The soft taper eventually equals one throughout the lambda support. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open Canonical.CellRegion

set_option autoImplicit false

private theorem stage_plateau_bounds {j : ℕ} (hj : 3 ≤ j) :
    2 * (j : ℝ) ≤ Real.exp ((j : ℝ) ^ 4) / 2 ∧
      Real.log (j : ℝ) ≤ 8 * Real.log (bandScale j) := by
  have hj₃ : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : 0 < (j : ℝ) := (by norm_num : (0 : ℝ) < 3).trans_le hj₃
  have hCube : (4 : ℝ) ≤ (j : ℝ) ^ 3 :=
    (by norm_num : (4 : ℝ) ≤ (3 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) hj₃ 3)
  have hFourth : 4 * (j : ℝ) ≤ (j : ℝ) ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    exact mul_le_mul_of_nonneg_right hCube hj₀.le
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    linarith only [hFourth, Real.add_one_le_exp ((j : ℝ) ^ 4)]
  · have hLog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hj₀ (3 / 4 : ℝ))
    rw [Real.log_rpow hj₀] at hLog
    rw [bandScale, Real.log_exp]
    linarith only [hLog, Real.rpow_nonneg hj₀.le (3 / 4 : ℝ)]

/-- At every active stage all nonzero lambda weights lie in the
plateau of the soft taper, uniformly over the profiles. -/
theorem high_angular_plateau {j : ℕ} (hj : 3 ≤ j) :
    ∀ F : Profiles, ∀ w, F.lambda j w ≠ 0 → theta F j w = 1 := by
  intro F w hw
  obtain ⟨hExp, hLog⟩ := stage_plateau_bounds hj
  have hj₀ : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hTwoJ : 0 < 2 * (j : ℝ) := by positivity
  have hSupport : w ∈ Ioo ((2 * (j : ℝ))⁻¹) (j : ℝ) :=
    F.lambdaSupport j hj (subset_closure (show w ∈ Function.support (F.lambda j) from hw))
  have hw₀ : 0 < w := (inv_pos.mpr hTwoJ).trans hSupport.1
  have hStep : 2 ≤ w * Real.exp ((j : ℝ) ^ 4) := calc
    _ ≤ (2 * (j : ℝ))⁻¹ * Real.exp ((j : ℝ) ^ 4) := by
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ hTwoJ).mpr
      linarith only [hExp]
    _ ≤ _ := mul_le_mul_of_nonneg_right hSupport.1.le (Real.exp_pos _).le
  have hBand : 0 ≤ 8 * Real.log (bandScale j) := by
    rw [bandScale, Real.log_exp]
    positivity
  have hTurn : (Real.log w - 8 * Real.log (bandScale j)) /
      (8 * Real.log (bandScale j)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((Real.log_le_log hw₀ hSupport.2.le).trans hLog)) hBand
  rw [theta, ite_eq_right (not_le.mpr hw₀), F.stepUpper _ hStep]
  dsimp only
  rw [F.turnLower _ hTurn, Real.cos_zero, one_mul]

/-- The squared lambda weight is bounded by the squared soft taper
on the entire frequency line. -/
theorem high_angular_lambda_sq_le {j : ℕ} (hj : 3 ≤ j) :
    ∀ F : Profiles, ∀ w, (F.lambda j w) ^ 2 ≤ (theta F j w) ^ 2 := by
  intro F w
  by_cases h : F.lambda j w = 0
  · rw [h]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (theta F j w)
  · rw [high_angular_plateau hj F w h]
    exact pow_le_pow_left₀ (F.lambdaRange j w).1 (F.lambdaRange j w).2 2

end QG.Scalar.Fields
