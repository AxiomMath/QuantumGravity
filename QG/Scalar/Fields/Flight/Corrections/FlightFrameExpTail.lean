import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section
namespace QG.Scalar.Fields
set_option autoImplicit false

theorem flight_frame_exp_tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (u : E) (n : ℕ) :
    ‖NormedSpace.exp A u - ∑ j ∈ Finset.range n, (j.factorial:ℝ)⁻¹ • (A^j) u‖ ≤
      Real.exp ‖A‖ * ‖(A^n) u‖ := by
  let term (j : ℕ) : E := (j.factorial : ℝ)⁻¹ • (A ^ j) u
  let bound (j : ℕ) : ℝ := (j.factorial : ℝ)⁻¹ * ‖A‖ ^ j
  have hSeries : HasSum term (NormedSpace.exp A u) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).mapL
      (ContinuousLinearMap.apply ℝ E u)
  have hBound : HasSum bound (Real.exp ‖A‖) := by
    simpa only [bound, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖)
  have hTail : NormedSpace.exp A u - ∑ j ∈ Finset.range n, term j =
      ∑' j, term (j + n) := by
    rw [← hSeries.tsum_eq, ← hSeries.summable.sum_add_tsum_nat_add n,
      add_sub_cancel_left]
  have hDom (j : ℕ) : ‖term (j + n)‖ ≤ bound j * ‖(A ^ n) u‖ := by
    have hApply : ‖(A ^ j) ((A ^ n) u)‖ ≤ ‖A‖ ^ j * ‖(A ^ n) u‖ := by
      cases j with
      | zero => simp only [pow_zero, one_apply_eq_self, one_mul, le_refl]
      | succ j =>
        exact ((A ^ (j + 1)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_pow_le' A (Nat.succ_pos j)) (norm_nonneg _))
    have hCoeff : (((j + n).factorial : ℝ)⁻¹) ≤ (j.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right j n))
    calc
      ‖term (j + n)‖ = ((j + n).factorial : ℝ)⁻¹ * ‖(A ^ j) ((A ^ n) u)‖ := by
        dsimp only [term]
        rw [pow_add, mul_apply_eq_comp, norm_smul, norm_inv,
          Real.norm_natCast]
      _ ≤ (j.factorial : ℝ)⁻¹ * (‖A‖ ^ j * ‖(A ^ n) u‖) :=
        mul_le_mul hCoeff hApply (norm_nonneg _) (by positivity)
      _ = bound j * ‖(A ^ n) u‖ := by simp only [bound, mul_assoc]
  have hMajor := hBound.mul_right ‖(A ^ n) u‖
  have hAbs := hMajor.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom
  change ‖NormedSpace.exp A u - ∑ j ∈ Finset.range n, term j‖ ≤ _
  rw [hTail]
  calc
    _ ≤ ∑' j, ‖term (j + n)‖ := norm_tsum_le_tsum_norm hAbs
    _ ≤ ∑' j, bound j * ‖(A ^ n) u‖ := hAbs.tsum_le_tsum hDom hMajor.summable
    _ = _ := hMajor.tsum_eq

end QG.Scalar.Fields
