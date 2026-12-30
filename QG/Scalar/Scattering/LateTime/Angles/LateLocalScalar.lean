import QG.Scalar.Scattering.Shifts.HardShiftWindow

/-! Scalar secant bounds for the hard-shift mask and sampled densities. -/

noncomputable section

open Filter Polynomial Set
open scoped Topology

namespace QG.Scalar.Scattering

private theorem lateLocalScalar_lipschitz (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hleft : ∀ x < 0, ‖deriv f x‖ ≤ 1) (hright : ∀ x > 1, ‖deriv f x‖ ≤ 1) :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, ‖f x - f y‖ ≤ C*‖x-y‖ := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    hf.continuous_deriv_one.norm.continuousOn
  refine ⟨max M 1, zero_le_one.trans (le_max_right _ _), ?_⟩
  have hbound (x : ℝ) : ‖deriv f x‖ ≤ max M 1 := by
    by_cases h₀ : x < 0
    · exact (hleft x h₀).trans (le_max_right _ _)
    by_cases h₁ : x ≤ 1
    · exact (hM (mem_image_of_mem _ (show x ∈ Icc (0 : ℝ) 1 from
        ⟨le_of_not_gt h₀,h₁⟩))).trans (le_max_left _ _)
    · exact (hright x (lt_of_not_ge h₁)).trans (le_max_right _ _)
  intro x y
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
    (fun t _ => hf.differentiable one_ne_zero t) (fun t _ => hbound t)
    convex_univ (mem_univ y) (mem_univ x)

private theorem lateLocalScalar_deriv_const {f : ℝ → ℝ} {x r : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => r) : deriv f x = 0 :=
  ((hasDerivAt_const x r).congr_of_eventuallyEq h).deriv

theorem late_glue_lipschitz :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, ‖expNegInvGlue x - expNegInvGlue y‖ ≤ C*‖x-y‖ := by
  apply lateLocalScalar_lipschitz expNegInvGlue expNegInvGlue.contDiff
  · intro x hx
    have hz : deriv expNegInvGlue x = 0 := lateLocalScalar_deriv_const (r := 0) (by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le)
    rw [hz, norm_zero]
    exact zero_le_one
  · intro x hx
    have hx₀ : 0 < x := zero_lt_one.trans hx
    have hd : HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
      simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) x
    have hpow : (x⁻¹)^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hx₀.le)
      (by simpa only [inv_one] using inv_anti₀ zero_lt_one hx.le)
    have hglue : expNegInvGlue x ≤ 1 := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr hx₀), ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (inv_nonneg.mpr hx₀.le))
    rw [hd.deriv, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))]
    exact (mul_le_mul_of_nonneg_right hpow (expNegInvGlue.nonneg _)).trans
      (by simpa only [one_mul] using hglue)

theorem late_step_lipschitz :
    ∃ C ≥ (0 : ℝ), ∀ x y : ℝ, ‖Real.smoothTransition x - Real.smoothTransition y‖ ≤ C*‖x-y‖ := by
  apply lateLocalScalar_lipschitz Real.smoothTransition Real.smoothTransition.contDiff
  · intro x hx
    have hz : deriv Real.smoothTransition x = 0 := lateLocalScalar_deriv_const (r := 0) (by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le)
    rw [hz, norm_zero]
    exact zero_le_one
  · intro x hx
    have hz : deriv Real.smoothTransition x = 0 := lateLocalScalar_deriv_const (r := 1) (by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le)
    rw [hz, norm_zero]
    exact zero_le_one

theorem late_log_box {T x y : ℝ} (hT : 1 ≤ T)
    (hx : x ∈ Icc (2*T)⁻¹ T) (hy : y ∈ Icc (2*T)⁻¹ T) :
    ‖Real.log x‖ ≤ 2*T ∧ ‖Real.log x - Real.log y‖ ≤ 2*T*‖x-y‖ := by
  have hδ : 0 < (2*T)⁻¹ := inv_pos.mpr (mul_pos two_pos (zero_lt_one.trans_le hT))
  have hpos (u : ℝ) (hu : u ∈ Icc (2*T)⁻¹ T) : 0 < u := hδ.trans_le hu.1
  have hInv (u : ℝ) (hu : u ∈ Icc (2*T)⁻¹ T) : u⁻¹ ≤ 2*T := by
    simpa only [inv_inv] using inv_anti₀ hδ hu.1
  constructor
  · rw [Real.norm_eq_abs, abs_le]
    have hlo := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos x hx))
    rw [Real.log_inv] at hlo
    exact ⟨by linarith only [hlo,hInv x hx],
      by linarith only [Real.log_le_sub_one_of_pos (hpos x hx),hx.2,hT]⟩
  · refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u hu => (Real.hasDerivAt_log (hpos u hu).ne').differentiableAt)
      (fun u hu => ?_) (convex_Icc _ _) hy hx
    rw [(Real.hasDerivAt_log (hpos u hu).ne').deriv,
      Real.norm_of_nonneg (inv_nonneg.mpr (hpos u hu).le)]
    exact hInv u hu

end QG.Scalar.Scattering
