import QG.Canonical.Scattering
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The normalized shift average used in the formation factor. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace FourierTransform ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

theorem profile_eq_glue (v : ℝ) : profile v = expNegInvGlue (1 - 4 * v ^ 2) := by
  have hv : 0 < 1 - 4 * v ^ 2 ↔ |v| < 1 / 2 := by
    calc
      0 < 1 - 4 * v ^ 2 ↔ v ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        constructor <;> intro h <;> nlinarith
      _ ↔ _ := by rw [sq_lt_sq, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  by_cases h : |v| < (1 / 2 : ℝ)
  · rw [profile, ite_eq_left h, expNegInvGlue, ite_eq_right (not_le.mpr (hv.mpr h)), neg_div, one_div]
  · rw [profile, ite_eq_right h, expNegInvGlue.zero_of_nonpos (le_of_not_gt (fun hp => h (hv.mp hp)))]

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  simp only [show profile = fun v => expNegInvGlue (1 - 4 * v ^ 2) from funext profile_eq_glue]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

theorem hasCompactSupport_profile : HasCompactSupport profile := by
  refine (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ isClosed_Icc)
  intro v hv
  have h : |v| < (1 / 2 : ℝ) := by
    by_contra hn
    exact hv (ite_eq_right hn)
  exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2.le⟩

theorem profile_nonneg (v : ℝ) : 0 ≤ profile v := by
  rw [profile_eq_glue]
  exact expNegInvGlue.nonneg _

theorem integral_profile_pos : 0 < ∫ v, profile v := by
  refine contDiff_profile.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : ℝ)) hasCompactSupport_profile profile_nonneg ?_
  rw [profile_eq_glue]
  exact (expNegInvGlue.pos_of_pos (by norm_num)).ne'

private theorem cis_norm (u : ℝ) : ‖cis u‖ = 1 := by
  rw [cis, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I u

theorem shiftChar_zero : shiftChar 0 = 1 := by
  simp only [shiftChar, neg_zero, zero_mul, Complex.ofReal_zero, cis, mul_zero,
    Complex.exp_zero, one_mul, integral_complex_ofReal]
  exact div_self (Complex.ofReal_ne_zero.mpr integral_profile_pos.ne')

theorem norm_shiftChar_le (u : ℝ) : ‖shiftChar u‖ ≤ 1 := by
  rw [shiftChar, norm_div, Complex.norm_real, Real.norm_of_nonneg integral_profile_pos.le,
    div_le_iff₀ integral_profile_pos, one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, cis_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (profile_nonneg _)]

private theorem shiftChar_eq_fourier (u : ℝ) :
    shiftChar u = 𝓕 (fun v => (profile v : ℂ)) (u / (2 * Real.pi)) / (∫ v, profile v) := by
  rw [shiftChar, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have he : -2 * Real.pi * v * (u / (2 * Real.pi)) = -u * v := by
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [he, cis, mul_comm Complex.I, smul_eq_mul]

theorem continuous_shiftChar : Continuous shiftChar := by
  let f := fun v => (profile v : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp contDiff_profile.continuous
  have hs : HasCompactSupport f := by
    apply hasCompactSupport_profile.mono
    exact fun v hv => by simpa [f, Function.mem_support] using hv
  have hF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (hf.integrable_of_hasCompactSupport hs)
  simp only [show shiftChar = fun u => 𝓕 f (u / (2 * Real.pi)) / (∫ v, profile v)
    from funext shiftChar_eq_fourier]
  exact (hF.comp (continuous_id.div_const _)).div_const _

private theorem tendsto_frequency_scale :
    Tendsto (fun u : ℝ => u / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
  have hp : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
  rw [← comap_norm_atTop, tendsto_comap_iff]
  change Tendsto (fun u : ℝ => ‖u / (2 * Real.pi)‖) (cocompact ℝ) atTop
  simp only [Real.norm_eq_abs, abs_div, abs_of_pos hp]
  have h : Tendsto (fun u : ℝ => ‖u‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  simp only [Real.norm_eq_abs] at h
  exact h.atTop_div_const hp

theorem tendsto_shiftChar_cocompact : Tendsto shiftChar (cocompact ℝ) (𝓝 0) := by
  have h := (Real.zero_at_infty_fourier (fun v => (profile v : ℂ))).comp tendsto_frequency_scale
  have he : shiftChar = fun u => 𝓕 (fun v => (profile v : ℂ)) (u / (2 * Real.pi)) /
      (∫ v, profile v) := funext shiftChar_eq_fourier
  rw [he]
  simpa only [Function.comp_apply, zero_div] using h.div_const ((∫ v, profile v : ℝ) : ℂ)

theorem tendsto_shiftChar_atTop : Tendsto shiftChar atTop (𝓝 0) :=
  tendsto_shiftChar_cocompact.mono_left atTop_le_cocompact

theorem tendsto_shiftChar_atBot : Tendsto shiftChar atBot (𝓝 0) :=
  tendsto_shiftChar_cocompact.mono_left atBot_le_cocompact

theorem norm_formation_le (c : Constants) (a : ℝ) (t : Option ℝ) (k l : Space3) :
    ‖formation c a t k l‖ ≤ 2 := by
  cases t with
  | none => simp [formation]
  | some s =>
    let w := a ^ 6 * s * ‖l‖ / c.hbar
    let z := cis (w * (1 - ⟪unitDirection k, unitDirection l⟫_ℝ)) *
      shiftChar (w / (1 + |Real.log a|))
    change ‖1 - z‖ ≤ 2
    calc
      ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 := by
        simp only [z, norm_mul, cis_norm, one_mul, norm_one]
        linarith [norm_shiftChar_le (w / (1 + |Real.log a|))]

theorem tendsto_formation {ι : Type*} {F : Filter ι} (c : Constants)
    (a s : ι → ℝ) (k l : ι → Space3)
    (h : Tendsto (fun i => |a i ^ 6 * s i * ‖l i‖ / c.hbar| / (1 + |Real.log (a i)|))
      F atTop) :
    Tendsto (fun i => formation c (a i) (some (s i)) (k i) (l i)) F (𝓝 1) := by
  let w i := a i ^ 6 * s i * ‖l i‖ / c.hbar
  let frequency i := w i / (1 + |Real.log (a i)|)
  have hfrequency : Tendsto frequency F (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    change Tendsto (fun i => ‖frequency i‖) F atTop
    have habs (i : ι) : ‖frequency i‖ = |w i| / (1 + |Real.log (a i)|) := by
      change |w i / (1 + |Real.log (a i)|)| = _
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |Real.log (a i)|)]
    simpa only [habs] using h
  have hs := (tendsto_shiftChar_cocompact.comp hfrequency).norm
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_apply, norm_zero] at hs
  refine hs.congr' (Eventually.of_forall fun i => ?_)
  change ‖shiftChar (frequency i)‖ = dist (formation c (a i) (some (s i)) (k i) (l i)) 1
  rw [dist_eq_norm]
  let X := cis (w i * (1 - ⟪unitDirection (k i), unitDirection (l i)⟫_ℝ)) *
    shiftChar (frequency i)
  change ‖shiftChar (frequency i)‖ = ‖(1 - X) - 1‖
  rw [show (1 - X) - 1 = -X by abel, norm_neg]
  simp only [X, norm_mul, cis_norm, one_mul]

end QG.Scalar.Scattering
