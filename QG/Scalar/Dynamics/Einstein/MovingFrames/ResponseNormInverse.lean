import QG.Scalar.Dynamics.Einstein.MovingFrames.ExpansionCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Normalization of the quadratic response of a scalar overlap. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- At a unit-norm maximum the normalization has no linear term, and
its quadratic coefficient is minus half the squared-norm coefficient. -/
theorem response_norm_inverse {z : ℝ → ℂ} {a b : ℂ}
    (h0 : ‖z 0‖ = 1) (h : ∀ᶠ t in 𝓝 (0 : ℝ), ‖z t‖ ≤ 1)
    (hx : ResponseExpansion (fun t => ((‖z t‖^2 : ℝ) : ℂ)) a b) :
    a = 0 ∧ Tendsto (fun t => (‖z t‖ : ℂ)⁻¹) (𝓝[≠] 0) (𝓝 1) ∧
      ResponseExpansion (fun t => (‖z t‖ : ℂ)⁻¹) 0 (-(1/2 : ℂ) * b) := by
  let F (t : ℝ) := ((‖z t‖^2 : ℝ) : ℂ)
  have hF₀ : F 0 = 1 := by simp only [F, h0, one_pow, Complex.ofReal_one]
  have hQ : ResponseExpansion F a b := hx
  unfold ResponseExpansion at hQ
  have hd : HasDerivAt F a 0 := by
    have hTime : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hScaled := (hTime.smul hQ).add (tendsto_const_nhds (x := a))
    rw [zero_smul, zero_add] at hScaled
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    apply hScaled.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : t ≠ 0 := ht
    have htCancel : t * (t^2)⁻¹ = t⁻¹ := by field_simp
    rw [zero_add, smul_smul, htCancel, smul_sub, smul_smul, inv_mul_cancel₀ ht₀,
      one_smul, sub_add_cancel]
  have hdReal : HasDerivAt (fun t => ‖z t‖^2) a.re 0 := by
    simpa only [F, Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hMax : IsLocalMax (fun t => ‖z t‖^2) 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), ‖z t‖^2 ≤ ‖z 0‖^2
    rw [h0]
    exact h.mono fun t ht => pow_le_pow_left₀ (norm_nonneg _) ht 2
  have haRe : a.re = 0 := hMax.hasDerivAt_eq_zero hdReal
  have hd₀ : HasDerivAt F 0 0 := by
    simpa only [F, Function.comp_def, Complex.ofRealCLM_apply, haRe, Complex.ofReal_zero] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hdReal
  have ha : a = 0 := hd.unique hd₀
  have hSq : Tendsto (fun t => ‖z t‖^2) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [h0, one_pow] using hdReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hNorm : Tendsto (fun t => ‖z t‖) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hSq
  have hNc : Tendsto (fun t => (‖z t‖ : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hNorm
  refine ⟨ha, by simpa only [inv_one] using hNc.inv₀ (by norm_num : (1 : ℂ) ≠ 0), ?_⟩
  have hDen : Tendsto (fun t => (‖z t‖ : ℂ) * (1 + (‖z t‖ : ℂ))) (𝓝[≠] 0) (𝓝 (2 : ℂ)) := by
    simpa only [one_mul, show (1 : ℂ)+1 = 2 by norm_num] using hNc.mul (hNc.const_add 1)
  have hb : Tendsto (fun t : ℝ => (t^2)⁻¹ • (F t - 1)) (𝓝[≠] 0) (𝓝 ((1/2 : ℝ) • b)) := by
    simpa only [ha, smul_zero, sub_zero, hF₀] using hQ
  have hCoeff : -((1/2 : ℝ) • b) / 2 = (1/2 : ℝ) • (-(1/2 : ℂ) * b) := by
    norm_num [Complex.real_smul, div_eq_mul_inv]
    ring
  unfold ResponseExpansion
  rw [← hCoeff]
  simp only [h0, Complex.ofReal_one, inv_one, smul_zero, sub_zero]
  apply (hb.neg.div hDen (by norm_num : (2 : ℂ) ≠ 0)).congr'
  filter_upwards [hNc.eventually_ne (by norm_num : (1 : ℂ) ≠ 0),
    hDen.eventually_ne (by norm_num : (2 : ℂ) ≠ 0)] with t ht hdt
  let w := (‖z t‖ : ℂ)
  have hId : -(w^2 - 1) / (w * (1+w)) = w⁻¹ - 1 := by
    have hPlus : 1+w ≠ 0 := (mul_ne_zero_iff.mp hdt).2
    field_simp [show w ≠ 0 from ht, hPlus]
    ring
  change -((t^2)⁻¹ • (((‖z t‖^2 : ℝ) : ℂ) - 1)) / (w * (1+w)) =
    (t^2)⁻¹ • (w⁻¹ - 1)
  rw [Complex.ofReal_pow, Complex.real_smul, Complex.real_smul, ← hId]
  ring

end QG.Scalar.Fields
