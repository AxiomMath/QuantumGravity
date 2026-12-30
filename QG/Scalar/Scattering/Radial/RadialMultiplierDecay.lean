import QG.Scalar.Scattering.Radial.RadialFreeLimit

/-! Quantitative signed limits of the exact canonical principal-value multiplier. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform SchwartzMap ContDiff

namespace QG.Scalar.Scattering
open QG.Canonical.LogMass

open private radialMultiplier_neg from QG.Scalar.Scattering.Radial.RadialFreeLimit

private def cutoffSchwartz (ϑ : Cutoff) : 𝓢(ℝ, ℂ) := by
  have hK : HasCompactSupport (fun r => (ϑ.value r : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1) 1) isCompact_Icc
    intro r hr
    apply Ioo_subset_Icc_self (ϑ.support (subset_closure ?_))
    exact fun h => hr (by simp [h])
  exact hK.toSchwartzMap (contDiff_infty.mpr fun n => Complex.ofRealCLM.contDiff.comp (ϑ.smooth n))

private def cutoffSine (ϑ : Cutoff) (s : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ϑ.value r * Real.sin (2 * Real.pi * r * s) / r

private theorem radialMultiplier_cutoffSine (ϑ : Cutoff) (s : ℝ) :
    radialMultiplier ϑ 1 s = ((-2 / Real.pi * cutoffSine ϑ s : ℝ) : ℂ) * Complex.I := by
  rw [radialMultiplier_eq_sine]
  simp only [one_mul, cutoffSine]

private theorem hasDerivAt_cutoffSine_integral (ϑ : Cutoff) (s : ℝ) :
    HasDerivAt (cutoffSine ϑ)
      (∫ r in Ioi (0 : ℝ), 2 * Real.pi * ϑ.value r * Real.cos (2 * Real.pi * r * s)) s := by
  let F (s r : ℝ) := ϑ.value r * Real.sin (2 * Real.pi * r * s) / r
  let G (s r : ℝ) := 2 * Real.pi * ϑ.value r * Real.cos (2 * Real.pi * r * s)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hcut : Integrable (fun r => |ϑ.value r|) := by
    have h := ((cutoffSchwartz ϑ).integrable (μ := (volume : Measure ℝ))).norm
    change Integrable (fun r => ‖(ϑ.value r : ℂ)‖) at h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h
  have hs (s : ℝ) : Measurable (F s) := by
    unfold F
    exact ((ϑ.smooth 0).continuous.measurable.mul (by fun_prop)).div measurable_id
  have hG (s : ℝ) : Measurable (G s) := by
    unfold G
    exact (measurable_const.mul (ϑ.smooth 0).continuous.measurable).mul (by fun_prop)
  have hF : Integrable (F s) μ := by
    refine ((hcut.mul_const |2 * Real.pi * s|).integrableOn).mono' (hs s).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    have hr₀ : 0 < r := hr
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr₀]
    apply (div_le_iff₀ hr₀).mpr
    have hh := Real.abs_sin_le_abs (x := 2 * Real.pi * r * s)
    rw [show |2 * Real.pi * r * s| = |2 * Real.pi * s| * r by
      rw [show 2 * Real.pi * r * s = (2 * Real.pi * s) * r by ring, abs_mul, abs_of_pos hr₀]] at hh
    calc
      |ϑ.value r| * |Real.sin (2 * Real.pi * r * s)| ≤
          |ϑ.value r| * (|2 * Real.pi * s| * r) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ = |ϑ.value r| * |2 * Real.pi * s| * r := (mul_assoc _ _ _).symm
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := μ) (s := univ) (bound := fun r => (2 * Real.pi) * |ϑ.value r|) (x₀ := s)
    univ_mem (Eventually.of_forall fun s => (hs s).aestronglyMeasurable) hF
    (hG s).aestronglyMeasurable ?_ (hcut.const_mul _).integrableOn ?_
  · exact h.2
  · exact Eventually.of_forall fun r s _ => by
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)]
      exact mul_le_of_le_one_right (by positivity [Real.pi_pos]) (Real.abs_cos_le_one _)
  · dsimp [μ]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr s _
    have hr₀ : 0 < r := hr
    have hd := ((((hasDerivAt_id' s).const_mul (2 * Real.pi * r)).sin).const_mul (ϑ.value r)).div_const r
    refine hd.congr_deriv ?_
    dsimp [G]
    field_simp [hr₀.ne']

private theorem even_cosine_integral (ϑ : Cutoff) (s : ℝ) :
    (𝓕 (cutoffSchwartz ϑ : ℝ → ℂ) s).re =
      2 * ∫ r in Ioi (0 : ℝ), ϑ.value r * Real.cos (2 * Real.pi * r * s) := by
  let f := fun r : ℝ => ϑ.value r * Real.cos (2 * Real.pi * r * s)
  have hg : Integrable (fun r : ℝ => Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
      cutoffSchwartz ϑ r) := by
    refine ((cutoffSchwartz ϑ).integrable (μ := (volume : Measure ℝ))).norm.mono' ?_ ?_
    · exact (show Continuous (fun r : ℝ => Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I)) by
        fun_prop).aestronglyMeasurable.smul (cutoffSchwartz ϑ).continuous.aestronglyMeasurable
    · exact Eventually.of_forall fun r => by simp [Complex.norm_exp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hre := integral_re hg
  change (∫ r : ℝ, (Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
    cutoffSchwartz ϑ r).re) = _ at hre
  change _ = (∫ r : ℝ, Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
    cutoffSchwartz ϑ r).re at hre
  rw [← hre]
  have he (r : ℝ) :
      (Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) • cutoffSchwartz ϑ r).re = f r := by
    change (Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) * (ϑ.value r : ℂ)).re = f r
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_mul, mul_zero, sub_self, add_zero]
    rw [show -2 * Real.pi * r * s = -(2 * Real.pi * r * s) by ring, Real.cos_neg]
    exact mul_comm _ _
  simp_rw [he]
  have hi : Integrable f := by
    have h := hg.re
    change Integrable (fun r => (Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
      cutoffSchwartz ϑ r).re) at h
    simpa only [he] using h
  have hs : (∫ r in Iio (0 : ℝ), f r) = ∫ r in Ioi (0 : ℝ), f r := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self ((Iio (0 : ℝ)).indicator f) volume]
    apply integral_congr_ae (Eventually.of_forall fun r => ?_)
    have hem : -r ∈ Iio (0 : ℝ) ↔ r ∈ Ioi (0 : ℝ) := by simp
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem (hem.mpr hr), indicator_of_mem hr]
      dsimp [f]
      rw [ϑ.even, mul_neg, neg_mul, Real.cos_neg]
    · rw [indicator_of_notMem (fun h => hr (hem.mp h)), indicator_of_notMem hr]
  change (∫ r, f r) = 2 * _
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    integral_Iic_eq_integral_Iio, hs, two_mul]

private theorem hasDerivAt_cutoffSine (ϑ : Cutoff) (s : ℝ) :
    HasDerivAt (cutoffSine ϑ) (Real.pi * (𝓕 (cutoffSchwartz ϑ : ℝ → ℂ) s).re) s := by
  refine (hasDerivAt_cutoffSine_integral ϑ s).congr_deriv ?_
  rw [even_cosine_integral, ← mul_assoc, mul_comm Real.pi 2, ← integral_const_mul]
  congr 1
  funext r
  ring

private theorem cutoffSine_atTop (ϑ : Cutoff) : Tendsto (cutoffSine ϑ) atTop (𝓝 (Real.pi/2)) := by
  have h := (Complex.continuous_im.continuousAt.tendsto).comp (tendsto_radialMultiplier_atTop ϑ zero_lt_one)
  have he (s : ℝ) : cutoffSine ϑ s = -(Real.pi/2) * (radialMultiplier ϑ 1 s).im := by
    rw [radialMultiplier_cutoffSine, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero]
    field_simp [Real.pi_ne_zero]
  have hlim := h.const_mul (-Real.pi / 2)
  simp only [Function.comp_def, Complex.neg_im, Complex.I_im, mul_neg, mul_one, neg_div, neg_neg] at hlim
  exact hlim.congr (fun s => (he s).symm)

/-- Signed high-frequency decay of any prescribed polynomial order for the
canonical fixed-width principal value. The constant only uses the cutoff. -/
theorem radialMultiplier_signed_decay (ϑ : Cutoff) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ξ : ℝ, 0 < w →
      (0 < ξ → ‖radialMultiplier ϑ w ξ - (-Complex.I)‖ ≤ C / (w*ξ)^(n+1)) ∧
      (ξ < 0 → ‖radialMultiplier ϑ w ξ - Complex.I‖ ≤ C / (w*(-ξ))^(n+1)) := by
  let G := (𝓕 (cutoffSchwartz ϑ) : 𝓢(ℝ, ℂ))
  obtain ⟨C, hC, hdec⟩ := G.decay (n+2) 0
  simp only [norm_iteratedFDeriv_zero] at hdec
  have hdec' (x : ℝ) (hx : 0 < x) : ‖G x‖ ≤ C / x^(n+2) := by
    rw [le_div_iff₀ (pow_pos hx _), mul_comm]
    simpa only [Real.norm_of_nonneg hx.le] using hdec x
  have hb (x : ℝ) (hx : 0 < x) : |Real.pi/2 - cutoffSine ϑ x| ≤
      Real.pi * C / ((n+1 : ℕ) * x^(n+1)) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
      (fun y _ => hasDerivAt_cutoffSine ϑ y) (G.integrable.re.const_mul Real.pi).integrableOn
      (cutoffSine_atTop ϑ)
    rw [← h]
    have hpower : (-((n+2 : ℕ) : ℝ)) < -1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hrepr (y : ℝ) : (y^(n+2))⁻¹ = y ^ (-((n+2 : ℕ) : ℝ)) :=
      (Real.rpow_neg_natCast y (n+2)).symm
    have hi : IntegrableOn (fun y : ℝ => (y^(n+2))⁻¹) (Ioi x) := by
      simp_rw [hrepr]
      exact integrableOn_Ioi_rpow_of_lt hpower hx
    have hn : ∀ y ∈ Ioi x, ‖Real.pi * (𝓕 (cutoffSchwartz ϑ : ℝ → ℂ) y).re‖ ≤
        (Real.pi*C) * (y^(n+2))⁻¹ := by
      intro y hy
      have hy₀ := hx.trans hy
      rw [norm_mul, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_assoc, ← div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      exact (Complex.abs_re_le_norm _).trans (hdec' y hy₀)
    have hd := setIntegral_mono_on (G.integrable.re.const_mul Real.pi).norm.integrableOn
      (hi.const_mul (Real.pi*C)) measurableSet_Ioi hn
    rw [integral_const_mul] at hd
    have hval : (∫ y in Ioi x, (y^(n+2))⁻¹) = 1 / ((n+1 : ℕ) * x^(n+1)) := by
      simp_rw [hrepr]
      rw [integral_Ioi_rpow_of_lt hpower hx]
      push_cast
      rw [show -((n : ℝ) + 2) + 1 = -((n+1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg hx.le, Real.rpow_natCast]
      field_simp [hx.ne']
      ; norm_num
    rw [hval] at hd
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hd.trans_eq (by ring))
  have hpos (x : ℝ) (hx : 0 < x) : ‖radialMultiplier ϑ 1 x - (-Complex.I)‖ ≤
      (2*C/(n+1 : ℕ)) / x^(n+1) := by
    rw [radialMultiplier_cutoffSine]
    have he : ((-2 / Real.pi * cutoffSine ϑ x : ℝ) : ℂ) * Complex.I - -Complex.I =
        (((2 / Real.pi) * (Real.pi / 2 - cutoffSine ϑ x) : ℝ) : ℂ) * Complex.I := by
      push_cast
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hp]
      ; ring
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hb x hx) (by positivity)).trans_eq ?_
    field_simp [Real.pi_ne_zero]
  refine ⟨2*C/(n+1 : ℕ), by positivity, fun w ξ hw => ⟨?_, ?_⟩⟩
  · intro hξ
    have he : radialMultiplier ϑ w ξ = radialMultiplier ϑ 1 (w*ξ) := by simp [radialMultiplier]
    rw [he]
    exact hpos _ (mul_pos hw hξ)
  · intro hξ
    have he : radialMultiplier ϑ w ξ = -radialMultiplier ϑ 1 (w*(-ξ)) := by
      rw [← radialMultiplier_neg]
      simp [radialMultiplier]
    rw [he, show -radialMultiplier ϑ 1 (w*(-ξ)) - Complex.I =
      -(radialMultiplier ϑ 1 (w*(-ξ)) - -Complex.I) by ring, norm_neg]
    exact hpos _ (mul_pos hw (neg_pos.mpr hξ))

end QG.Scalar.Scattering
