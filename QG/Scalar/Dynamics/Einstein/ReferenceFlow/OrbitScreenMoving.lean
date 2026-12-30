import QG.Scalar.Fields.Newton.Readings.HighSymplecticEstimate

/-! Comparison with a moving test on the physical amplitude space. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- At the signed endpoint, a differentiable test with residual at most δ
is close to the forward symplectic trajectory from the same initial value. -/
theorem orbit_screen_moving
    {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace} {t : ℝ}
    {T : amplitudeSpace ≃L[ℝ] amplitudeSpace} {B δ : ℝ} {u : ℝ → amplitudeSpace}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hSym : ∀ x y, (⟪T x, T y⟫_ℂ).im = (⟪x, y⟫_ℂ).im)
    (hSkew : ∀ s ∈ uIcc 0 t, ∀ x y,
      (⟪K s x, y⟫_ℂ).im + (⟪x, K s y⟫_ℂ).im = 0)
    (hT : ∀ x, ∃ v : ℝ → amplitudeSpace, v 0 = x ∧ v t = T x ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s ∧ ‖v s‖ ≤ B * ‖x‖)
    (hu : ∀ s ∈ uIcc 0 t, ∃ w, HasDerivAt u w s ∧ ‖w - K s (u s)‖ ≤ δ) :
    ‖T (u 0) - u t‖ ≤ |t| * B^2 * δ := by
  let z := T.symm (u t) - u 0
  let x := Complex.I • z
  obtain ⟨v, hv₀, hvt, hv⟩ := hT x
  let pair (s : ℝ) := (⟪v s, u s⟫_ℂ).im
  have hPairBound (p q : amplitudeSpace) : ‖(⟪p, q⟫_ℂ).im‖ ≤ ‖p‖ * ‖q‖ := by
    rw [Real.norm_eq_abs]
    exact (RCLike.abs_im_le_norm (⟪p, q⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) p q)
  have hPairRate (s : ℝ) (hs : s ∈ uIcc 0 t) :
      DifferentiableAt ℝ pair s ∧ ‖deriv pair s‖ ≤ (B * ‖x‖) * δ := by
    obtain ⟨w, hw, hResidual⟩ := hu s hs
    have hDer := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s ((hv s hs).1.inner ℂ hw)
    change HasDerivAt pair (⟪v s, w⟫_ℂ + ⟪K s (v s), u s⟫_ℂ).im s at hDer
    have hCancel : (⟪v s, w⟫_ℂ + ⟪K s (v s), u s⟫_ℂ).im =
        (⟪v s, w - K s (u s)⟫_ℂ).im := by
      rw [Complex.add_im, inner_sub_right, Complex.sub_im]
      linarith only [hSkew s hs (v s) (u s)]
    rw [hCancel] at hDer
    refine ⟨hDer.differentiableAt, ?_⟩
    rw [hDer.deriv]
    exact (hPairBound _ _).trans (mul_le_mul (hv s hs).2 hResidual
      (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
  have hChange : ‖pair t - pair 0‖ ≤ ((B * ‖x‖) * δ) * ‖t - 0‖ :=
    (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hPairRate s hs).1) (fun s hs => (hPairRate s hs).2)
      left_mem_uIcc right_mem_uIcc
  have hEnd : pair t - pair 0 = (⟪x, z⟫_ℂ).im := by
    change (⟪v t, u t⟫_ℂ).im - (⟪v 0, u 0⟫_ℂ).im = (⟪x, T.symm (u t) - u 0⟫_ℂ).im
    have h := hSym x (T.symm (u t))
    rw [T.apply_symm_apply] at h
    rw [hvt, hv₀, h, inner_sub_right, Complex.sub_im]
  rw [hEnd, sub_zero, Real.norm_eq_abs] at hChange
  have hSquare : ‖(⟪x, z⟫_ℂ).im‖ = ‖z‖ ^ 2 := by
    change |(⟪Complex.I • z.1, z.1⟫_ℂ).im| = ‖z.1‖ ^ 2
    rw [inner_smul_left, Complex.conj_I, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, neg_mul, Complex.neg_im, Complex.I_mul_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hNorm : ‖x‖ = ‖z‖ := by rw [show x = Complex.I • z from rfl, norm_smul, Complex.norm_I, one_mul]
  have hInverse : ‖z‖ ≤ |t| * B * δ := by
    by_cases hz : ‖z‖ = 0
    · rw [hz]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) hB) hδ
    have hBound : ‖z‖ * ‖z‖ ≤ (|t| * B * δ) * ‖z‖ := calc
      _ = ‖(⟪x, z⟫_ℂ).im‖ := by rw [hSquare, pow_two]
      _ ≤ ((B * ‖x‖) * δ) * |t| := hChange
      _ = _ := by rw [hNorm]; ring
    exact le_of_mul_le_mul_right hBound (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  obtain ⟨q, _, hqt, hq⟩ := hT z
  have hForward : ‖T z‖ ≤ B * ‖z‖ := hqt ▸ (hq t right_mem_uIcc).2
  have hSub : T (u 0) - u t = -T z := by
    change _ = -T (T.symm (u t) - u 0)
    rw [map_sub, T.apply_symm_apply, neg_sub]
  rw [hSub, norm_neg]
  calc
    _ ≤ B * ‖z‖ := hForward
    _ ≤ B * (|t| * B * δ) := mul_le_mul_of_nonneg_left hInverse hB
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
