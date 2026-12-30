import QG.Scalar.Dynamics.Einstein.Response.ResponseCurveBounds
import Mathlib.Analysis.Calculus.Taylor

/-! A uniform quadratic Taylor estimate on a signed strength segment. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

set_option autoImplicit false

/-- A bound on the third derivative along the closed segment gives a cubic
Taylor remainder for either sign of the strength increment. -/
theorem response_weighted_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E} {G D b t : ℝ}
    (h : ∀ u ∈ uIcc b (b + t), ResponseCurveBound G D F u) :
    ‖F (b + t) - (F b + t • iteratedDeriv 1 F b + t^2 • ((1/2 : ℝ) • iteratedDeriv 2 F b))‖ ≤
      D * G^2 / 2 * |t|^3 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hUnique : UniqueDiffOn ℝ (uIcc b (b + t)) :=
    uniqueDiffOn_uIcc (fun he => ht (by linarith))
  have hWithin (j : ℕ) (hj : j ≤ 3) (s : ℝ) (hs : s ∈ uIcc b (b + t)) :
      iteratedDerivWithin j F (uIcc b (b + t)) s = iteratedDeriv j F s :=
    iteratedDerivWithin_eq_iteratedDeriv hUnique ((h s hs).smooth.of_le (by exact_mod_cast hj)) hs
  have hPoly : taylorWithinEval F 2 (uIcc b (b + t)) b (b + t) =
      F b + t • iteratedDeriv 1 F b + t^2 • ((1/2 : ℝ) • iteratedDeriv 2 F b) := by
    rw [taylorWithinEval_succ F 1, taylorWithinEval_succ F 0, taylor_within_zero_eval,
      hWithin 1 (by decide) b left_mem_uIcc, hWithin 2 (by decide) b left_mem_uIcc]
    norm_num [smul_smul, mul_comm]
  rw [← hPoly, taylor_integral_remainder (n := 2) (fun s hs => (h s hs).smooth.contDiffWithinAt)]
  have hInt :
      ‖∫ s in b..b+t, ((b+t-s)^2 / 2) • iteratedDerivWithin 3 F (uIcc b (b+t)) s‖ ≤
        (|t|^2 / 2 * (D * G^2)) * |b+t-b| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    have hs' := uIoc_subset_uIcc hs
    have hDist : |b+t-s| ≤ |t| := by
      simpa only [add_sub_cancel_left] using abs_sub_right_of_mem_uIcc hs'
    rw [hWithin 3 le_rfl s hs', norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hDist 2)
      (by norm_num)) (h s hs').third (norm_nonneg _) (by positivity)
  rw [Nat.factorial_two, Nat.cast_ofNat]
  exact hInt.trans_eq (by rw [add_sub_cancel_left]; ring)

end QG.Scalar.Dynamics.Einstein
