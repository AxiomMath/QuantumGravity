import QG.Scalar.Scattering.Radial.RadialDirichlet
import QG.Scalar.Scattering.LateTime.Groups.LogMassOscillation
import Mathlib.Analysis.Fourier.LpSpace

/-! The fixed-width radial multiplier and its signed high-frequency limits.
The odd singularity is split into the exactly computable exponential model
and an absolutely integrable correction. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform
open scoped Topology FourierTransform ENNReal
namespace QG.Scalar.Scattering
open QG.Canonical.LogMass

private def radialResidual (ϑ : Cutoff) (r : ℝ) : ℝ :=
  (ϑ.value r - Real.exp (-r)) / r

private theorem cutoff_eq_zero_of_one_le (ϑ : Cutoff) {r : ℝ} (hr : 1 ≤ r) :
    ϑ.value r = 0 := by
  by_contra h
  exact (not_lt_of_ge hr) (ϑ.support (subset_closure h)).2

private theorem integrableOn_radialResidual (ϑ : Cutoff) :
    IntegrableOn (radialResidual ϑ) (Ioi 0) := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp ϑ.near_zero
  let a := min (δ / 2) 1
  have ha : 0 < a := lt_min (half_pos hδ) one_pos
  have hnear (r : ℝ) (hr : r ∈ Ioo 0 a) : ϑ.value r = 1 := by
    apply hδ'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
    exact hr.2.trans ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hm : Measurable (radialResidual ϑ) := by
    exact ((ϑ.smooth 0).continuous.measurable.sub (by fun_prop)).div measurable_id
  have hsmall : IntegrableOn (radialResidual ϑ) (Ioo 0 a) := by
    refine (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
      volume (Ioo (0 : ℝ) a) ≠ ∞)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr' : 0 < r := hr.1
    have hnon : 0 ≤ 1 - Real.exp (-r) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr'.le))
    rw [radialResidual, hnear r hr, Real.norm_of_nonneg (div_nonneg hnon hr'.le),
      div_le_one hr']
    linarith [Real.add_one_le_exp (-r)]
  have hmid : IntegrableOn (radialResidual ϑ) (Icc a 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (((ϑ.smooth 0).continuous.sub (by fun_prop)).continuousOn).div continuousOn_id
      (fun r hr => (ha.trans_le hr.1).ne')
  have hlarge : IntegrableOn (radialResidual ϑ) (Ioi 1) := by
    refine (integrableOn_exp_neg_Ioi 1).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 1 < r := hr
    rw [radialResidual, cutoff_eq_zero_of_one_le ϑ hr'.le, zero_sub,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (zero_lt_one.trans hr')]
    exact div_le_self (Real.exp_pos _).le hr'.le
  refine (hsmall.union (hmid.union hlarge)).mono_set ?_
  intro r hr
  by_cases h₁ : r < a
  · exact Or.inl ⟨hr, h₁⟩
  · by_cases h₂ : r ≤ 1
    · exact Or.inr (Or.inl ⟨le_of_not_gt h₁, h₂⟩)
    · exact Or.inr (Or.inr (lt_of_not_ge h₂))

private def radialResidualColumn (ϑ : Cutoff) : ℝ → ℂ :=
  (Ioi 0).indicator fun r => (radialResidual ϑ r : ℂ)

private theorem integrable_radialResidualColumn (ϑ : Cutoff) :
    Integrable (radialResidualColumn ϑ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_radialResidual ϑ).ofReal : IntegrableOn
      (fun r => (radialResidual ϑ r : ℂ)) (Ioi 0))

private theorem radialResidual_fourier_im (ϑ : Cutoff) (s : ℝ) :
    (𝓕 (radialResidualColumn ϑ) s).im =
      -(∫ r in Ioi (0 : ℝ), Real.sin (2 * Real.pi * r * s) * radialResidual ϑ r) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_neg]
  have hi : Integrable (fun r => Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
      radialResidualColumn ϑ r) := by
    refine (integrable_radialResidualColumn ϑ).norm.mono' ?_ ?_
    · have hc : Continuous (fun r : ℝ =>
          Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I)) := by fun_prop
      exact hc.aestronglyMeasurable.smul (integrable_radialResidualColumn ϑ).aestronglyMeasurable
    · exact Eventually.of_forall fun r => by simp [Complex.norm_exp]
  have hIm := integral_im hi
  change (∫ r, (Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
    radialResidualColumn ϑ r).im) =
      (∫ r, Complex.exp ((↑(-2 * Real.pi * r * s) : ℂ) * Complex.I) •
        radialResidualColumn ϑ r).im at hIm
  rw [← hIm, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae (Eventually.of_forall fun r => ?_)
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [radialResidualColumn, indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add, Complex.exp_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_sub, neg_zero, mul_one, add_zero,
      Real.exp_zero, one_mul]
    rw [show -2 * Real.pi * r * s = -(2 * Real.pi * r * s) by ring, Real.sin_neg, neg_mul]
  · rw [radialResidualColumn, indicator_of_notMem hr, indicator_of_notMem hr, smul_zero, Complex.zero_im]

/-- Fourier symbol for the constant-width radial transform in the convention
with negative exponential phase. The width multiplies the frequency. -/
def radialMultiplier (ϑ : Cutoff) (w ξ : ℝ) : ℂ :=
  -oddRadialModel (2 * Real.pi * (w * ξ)) +
    ((2 / Real.pi * (𝓕 (radialResidualColumn ϑ) (w * ξ)).im : ℝ) : ℂ) * Complex.I

/-- The symbol agrees with the odd sine integral with the sign and
normalization of the canonical principal-value kernel. -/
theorem radialMultiplier_eq_sine (ϑ : Cutoff) (w ξ : ℝ) :
    radialMultiplier ϑ w ξ =
      ((-2 / Real.pi * ∫ r in Ioi (0 : ℝ),
        ϑ.value r * Real.sin (2 * Real.pi * r * (w * ξ)) / r : ℝ) : ℂ) * Complex.I := by
  let s := 2 * Real.pi * (w * ξ)
  have he (r : ℝ) : s * r = 2 * Real.pi * r * (w * ξ) := by dsimp [s]; ring
  have h₁ : IntegrableOn (fun r => Real.exp (-r) * Real.sin (s * r) / r) (Ioi 0) := by
    have hm : Measurable (fun r : ℝ => Real.exp (-r) * Real.sin (s * r) / r) := by fun_prop
    refine ((integrableOn_exp_neg_Ioi 0).mul_const |s|).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    change ‖Real.exp (-r) * Real.sin (s * r) / r‖ ≤ Real.exp (-r) * |s|
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hr']
    apply (div_le_iff₀ hr').mpr
    have hb := Real.abs_sin_le_abs (x := s * r)
    rw [abs_mul, abs_of_pos hr'] at hb
    calc
      _ ≤ Real.exp (-r) * (|s| * r) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := (mul_assoc _ _ _).symm
  have h₂ : IntegrableOn (fun r => Real.sin (2 * Real.pi * r * (w * ξ)) * radialResidual ϑ r)
      (Ioi 0) := by
    have hm : Continuous (fun r : ℝ => Real.sin (2 * Real.pi * r * (w * ξ))) := by fun_prop
    refine (integrableOn_radialResidual ϑ).norm.mono' (hm.aestronglyMeasurable.mul
      (integrableOn_radialResidual ϑ).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun r => by
      rw [norm_mul, Real.norm_eq_abs (Real.sin _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hsum : (∫ r in Ioi (0 : ℝ), ϑ.value r * Real.sin (2 * Real.pi * r * (w * ξ)) / r) =
      (∫ r in Ioi (0 : ℝ), Real.exp (-r) * Real.sin (s * r) / r) +
      ∫ r in Ioi (0 : ℝ), Real.sin (2 * Real.pi * r * (w * ξ)) * radialResidual ϑ r := by
    rw [← integral_add h₁ h₂]
    exact integral_congr_ae (Eventually.of_forall fun r => by dsimp only; rw [he, radialResidual]; ring)
  unfold radialMultiplier oddRadialModel
  rw [radialResidual_fourier_im, hsum]
  push_cast
  ring

def radialMultiplierBound (ϑ : Cutoff) : ℝ :=
  1 + 2 / Real.pi * ∫ r, ‖radialResidualColumn ϑ r‖

theorem radialMultiplierBound_nonneg (ϑ : Cutoff) : 0 ≤ radialMultiplierBound ϑ := by
  unfold radialMultiplierBound
  exact add_nonneg zero_le_one (mul_nonneg (by positivity) (integral_nonneg fun r => norm_nonneg _))

/-- The constant is independent of the selected width and frequency. -/
theorem norm_radialMultiplier_le (ϑ : Cutoff) (w ξ : ℝ) :
    ‖radialMultiplier ϑ w ξ‖ ≤ radialMultiplierBound ϑ := by
  unfold radialMultiplierBound
  have hs (t : ℝ) : ‖oddRadialModel t‖ ≤ 1 := by
    unfold oddRadialModel
    rw [integral_dampedSin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
    have hb : |Real.arctan t| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have he : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq he
  exact (norm_add_le _ _).trans (by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
    refine add_le_add (hs _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Complex.abs_im_le_norm _).trans
      (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume _ _ _))

private theorem tendsto_radialResidual_atTop (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun ξ => (𝓕 (radialResidualColumn ϑ) (w * ξ)).im) atTop (𝓝 0) := by
  have ht : Tendsto (fun ξ : ℝ => w * ξ) atTop (cocompact ℝ) :=
    (tendsto_id.const_mul_atTop hw).mono_right atTop_le_cocompact
  simpa only [Function.comp_def, Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp
    ((Real.zero_at_infty_fourier (radialResidualColumn ϑ)).comp ht)

private theorem tendsto_radialResidual_atBot (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun ξ => (𝓕 (radialResidualColumn ϑ) (w * ξ)).im) atBot (𝓝 0) := by
  have ht : Tendsto (fun ξ : ℝ => w * ξ) atBot (cocompact ℝ) :=
    (tendsto_id.const_mul_atBot hw).mono_right atBot_le_cocompact
  simpa only [Function.comp_def, Complex.zero_im] using Complex.continuous_im.continuousAt.tendsto.comp
    ((Real.zero_at_infty_fourier (radialResidualColumn ϑ)).comp ht)

theorem tendsto_radialMultiplier_atTop (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) :
    Tendsto (radialMultiplier ϑ w) atTop (𝓝 (-Complex.I)) := by
  have ht : Tendsto (fun ξ : ℝ => 2 * Real.pi * (w * ξ)) atTop atTop :=
    ((tendsto_id.const_mul_atTop hw).const_mul_atTop (by positivity))
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_radialResidual_atTop ϑ hw).const_mul (2 / Real.pi))
  unfold radialMultiplier
  simpa [Function.comp_def] using (tendsto_oddRadialModel_atTop.comp ht).neg.add (hr.mul_const Complex.I)

theorem tendsto_radialMultiplier_atBot (ϑ : Cutoff) {w : ℝ} (hw : 0 < w) :
    Tendsto (radialMultiplier ϑ w) atBot (𝓝 Complex.I) := by
  have ht : Tendsto (fun ξ : ℝ => 2 * Real.pi * (w * ξ)) atBot atBot :=
    ((tendsto_id.const_mul_atBot hw).const_mul_atBot (by positivity))
  have hr := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_radialResidual_atBot ϑ hw).const_mul (2 / Real.pi))
  unfold radialMultiplier
  simpa [Function.comp_def] using (tendsto_oddRadialModel_atBot.comp ht).neg.add (hr.mul_const Complex.I)

theorem continuous_radialMultiplier (ϑ : Cutoff) (w : ℝ) :
    Continuous (radialMultiplier ϑ w) := by
  have hR : Continuous (𝓕 (radialResidualColumn ϑ)) := by
    rw [← Real.fourierTransform_toLp
      (memLp_one_iff_integrable.mpr (integrable_radialResidualColumn ϑ))]
    exact BoundedContinuousFunction.continuous _
  have hD : Continuous oddRadialModel := by
    have he : oddRadialModel = fun s =>
        ((2 / Real.pi * Real.arctan s : ℝ) : ℂ) * Complex.I := by
      funext s
      unfold oddRadialModel
      rw [integral_dampedSin]
    rw [he]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul Real.continuous_arctan)).mul
      continuous_const
  have hF : Continuous fun ξ : ℝ => 2 * Real.pi * (w * ξ) := by fun_prop
  have hW : Continuous fun ξ : ℝ => w * ξ := by fun_prop
  unfold radialMultiplier
  exact (hD.comp hF).neg.add ((Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_im.comp (hR.comp hW)))).mul continuous_const)

private abbrev LogMassL2 := Lp ℂ 2 (volume : Measure ℝ)

private theorem memLp_radialMultiplier_mul (ϑ : Cutoff) (w : ℝ) (f : LogMassL2) :
    MemLp (fun ξ => radialMultiplier ϑ w ξ * f ξ) 2 volume :=
  (Lp.memLp f).of_le_mul ((continuous_radialMultiplier ϑ w).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_radialMultiplier_le ϑ w ξ) (norm_nonneg _))

private def radialMultiplierLinear (ϑ : Cutoff) (w : ℝ) : LogMassL2 →ₗ[ℂ] LogMassL2 where
  toFun f := (memLp_radialMultiplier_mul ϑ w f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_radialMultiplier_mul ϑ w (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      (memLp_radialMultiplier_mul ϑ w f).coeFn_toLp,
      (memLp_radialMultiplier_mul ϑ w g).coeFn_toLp,
      Lp.coeFn_add ((memLp_radialMultiplier_mul ϑ w f).toLp _)
        ((memLp_radialMultiplier_mul ϑ w g).toLp _)] with ξ hfg hsum hf hg hs
    rw [hfg, hsum, hs]
    simp only [Pi.add_apply, hf, hg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_radialMultiplier_mul ϑ w (a • f)).coeFn_toLp, Lp.coeFn_smul a f,
      (memLp_radialMultiplier_mul ϑ w f).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_radialMultiplier_mul ϑ w f).toLp _)] with ξ haf h₁ hf h₂
    simp only [RingHom.id_apply]
    rw [haf, h₁, h₂]
    simp only [Pi.smul_apply, hf, smul_eq_mul]
    ring

private theorem radialMultiplierLinear_bound (ϑ : Cutoff) (w : ℝ) (f : LogMassL2) :
    ‖radialMultiplierLinear ϑ w f‖ ≤ radialMultiplierBound ϑ * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_radialMultiplier_mul ϑ w f).coeFn_toLp] with ξ hf
  change ‖((memLp_radialMultiplier_mul ϑ w f).toLp _) ξ‖ ≤ _
  rw [hf, norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_radialMultiplier_le ϑ w ξ) (norm_nonneg _)

/-- Uniform bounded log-mass operator obtained from the fixed-width radial
symbol by Plancherel on the scalar Lebesgue half densities. -/
def radialFourierOperator (ϑ : Cutoff) (w : ℝ) : LogMassL2 →L[ℂ] LogMassL2 :=
  fourierInvCLM ℂ LogMassL2 ∘L (radialMultiplierLinear ϑ w).mkContinuous
    (radialMultiplierBound ϑ) (radialMultiplierLinear_bound ϑ w) ∘L fourierCLM ℂ LogMassL2

theorem radialFourierOperator_norm_le (ϑ : Cutoff) (w : ℝ) :
    ‖radialFourierOperator ϑ w‖ ≤ radialMultiplierBound ϑ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (radialMultiplierBound_nonneg ϑ)
  intro f
  change ‖𝓕⁻ (radialMultiplierLinear ϑ w (𝓕 f))‖ ≤ _
  change ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (radialMultiplierLinear ϑ w (𝓕 f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  simpa only [Lp.norm_fourier_eq] using radialMultiplierLinear_bound ϑ w (𝓕 f)

theorem radialFourierOperator_fourier (ϑ : Cutoff) (w : ℝ) (f : LogMassL2) :
    (𝓕 (radialFourierOperator ϑ w f) : LogMassL2) =ᵐ[volume]
      fun ξ => radialMultiplier ϑ w ξ * (𝓕 f : LogMassL2) ξ := by
  change ((𝓕 (𝓕⁻ (radialMultiplierLinear ϑ w (𝓕 f))) : LogMassL2) : ℝ → ℂ) =ᵐ[volume] _
  rw [fourier_fourierInv_eq]
  exact (memLp_radialMultiplier_mul ϑ w (𝓕 f)).coeFn_toLp

end QG.Scalar.Scattering
