import QG.Scalar.Geometry.Normalization.EpochProjection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Inverse tangent estimates from the imaginary pairing along forward solutions. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open QG.Scalar.Geometry (amplitudeSpace)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

/-- A uniform bound for the forward solutions bounds the inverse tangent.
The displacement of a fixed label only costs the generator on that label. -/
theorem high_symplectic_estimate
    {K : ℝ → amplitudeSpace →L[ℝ] amplitudeSpace} {t : ℝ}
    {T : amplitudeSpace ≃L[ℝ] amplitudeSpace} {B δ : ℝ} {u : amplitudeSpace}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hSym : ∀ x y, (⟪T x, T y⟫_ℂ).im = (⟪x, y⟫_ℂ).im)
    (hSkew : ∀ s ∈ uIcc 0 t, ∀ x y,
      (⟪K s x, y⟫_ℂ).im + (⟪x, K s y⟫_ℂ).im = 0)
    (hT : ∀ x, ∃ v : ℝ → amplitudeSpace, v 0 = x ∧ v t = T x ∧
      ∀ s ∈ uIcc 0 t, HasDerivAt v (K s (v s)) s ∧ ‖v s‖ ≤ B * ‖x‖)
    (hu : ∀ s ∈ uIcc 0 t, ‖K s u‖ ≤ δ) :
    ‖T.symm.toContinuousLinearMap‖ ≤ B ∧ ‖T.symm u - u‖ ≤ |t| * B * δ := by
  have hPair (x y : amplitudeSpace) : ‖(⟪x, y⟫_ℂ).im‖ ≤ ‖x‖ * ‖y‖ := by
    rw [Real.norm_eq_abs]
    exact (RCLike.abs_im_le_norm (⟪x, y⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) x y)
  have hSquare (z : amplitudeSpace) : ‖(⟪Complex.I • z, z⟫_ℂ).im‖ = ‖z‖ ^ 2 := by
    change |(⟪Complex.I • z.1, z.1⟫_ℂ).im| = ‖z.1‖ ^ 2
    rw [inner_smul_left, Complex.conj_I, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, neg_mul, Complex.neg_im, Complex.I_mul_im,
      ← Complex.ofReal_pow, Complex.ofReal_re, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have hNormI (z : amplitudeSpace) : ‖Complex.I • z‖ = ‖z‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hCancel {z : amplitudeSpace} {M : ℝ} (hM : 0 ≤ M)
      (h : ‖z‖ ^ 2 ≤ M * ‖z‖) : ‖z‖ ≤ M := by
    by_cases hz : ‖z‖ = 0
    · rwa [hz]
    · rw [pow_two] at h
      exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro y
    let z := T.symm y
    let x := Complex.I • z
    obtain ⟨v, _, hvt, hv⟩ := hT x
    have hForward : ‖T x‖ ≤ B * ‖x‖ := hvt ▸ (hv t right_mem_uIcc).2
    change ‖z‖ ≤ B * ‖y‖
    apply hCancel (mul_nonneg hB (norm_nonneg _))
    calc
      _ = ‖(⟪x, z⟫_ℂ).im‖ := (hSquare z).symm
      _ = ‖(⟪T x, y⟫_ℂ).im‖ := by
        simpa only [z, T.apply_symm_apply] using congrArg norm (hSym x z).symm
      _ ≤ ‖T x‖ * ‖y‖ := hPair _ _
      _ ≤ (B * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right hForward (norm_nonneg _)
      _ = _ := by rw [show ‖x‖ = ‖z‖ from hNormI z]; ring
  · let z := T.symm u - u
    let x := Complex.I • z
    obtain ⟨v, hv₀, hvt, hv⟩ := hT x
    have hDer (s : ℝ) (hs : s ∈ uIcc 0 t) :
        HasDerivAt (fun q => (⟪v q, u⟫_ℂ).im) (-(⟪v s, K s u⟫_ℂ).im) s := by
      have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
        ((hv s hs).1.inner ℂ (hasDerivAt_const s u))
      change HasDerivAt (fun q => (⟪v q, u⟫_ℂ).im)
        (⟪v s, (0 : amplitudeSpace)⟫_ℂ + ⟪K s (v s), u⟫_ℂ).im s at hd
      have hMove : (⟪K s (v s), u⟫_ℂ).im = -(⟪v s, K s u⟫_ℂ).im := by
        linarith only [hSkew s hs (v s) u]
      simpa only [inner_zero_right, zero_add, hMove] using hd
    have hDerBound (s : ℝ) (hs : s ∈ uIcc 0 t) :
        ‖-(⟪v s, K s u⟫_ℂ).im‖ ≤ (B * ‖x‖) * δ := by
      rw [norm_neg]
      exact (hPair _ _).trans
        (mul_le_mul (hv s hs).2 (hu s hs) (norm_nonneg _) (mul_nonneg hB (norm_nonneg _)))
    have hChange : ‖(⟪v t, u⟫_ℂ).im - (⟪v 0, u⟫_ℂ).im‖ ≤ ((B * ‖x‖) * δ) * ‖t - 0‖ :=
      (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs => (hDer s hs).hasDerivWithinAt) hDerBound left_mem_uIcc right_mem_uIcc
    have hEnd : (⟪T x, u⟫_ℂ).im - (⟪x, u⟫_ℂ).im = (⟪x, z⟫_ℂ).im := by
      have h := hSym x (T.symm u)
      rw [T.apply_symm_apply] at h
      calc
        _ = (⟪x, T.symm u⟫_ℂ).im - (⟪x, u⟫_ℂ).im := congrArg (fun a : ℝ => a - _) h
        _ = _ := by
          change _ = (⟪x, T.symm u - u⟫_ℂ).im
          rw [inner_sub_right, Complex.sub_im]
    rw [hvt, hv₀, hEnd, sub_zero, Real.norm_eq_abs t] at hChange
    change ‖z‖ ≤ _
    apply hCancel (mul_nonneg (mul_nonneg (abs_nonneg _) hB) hδ)
    calc
      _ = ‖(⟪x, z⟫_ℂ).im‖ := (hSquare z).symm
      _ ≤ ((B * ‖x‖) * δ) * |t| := hChange
      _ = _ := by rw [show ‖x‖ = ‖z‖ from hNormI z]; ring

end QG.Scalar.Fields
