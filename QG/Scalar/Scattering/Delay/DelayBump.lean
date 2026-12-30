import QG.Canonical.RadialDelay
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A radial position bump with compact Fourier support for the delay gate. -/

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform RealInnerProductSpace Convolution ComplexConjugate Classical ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay

private def spectralProfile (x : Space3) : ℝ := Real.smoothTransition (1 - ‖x‖ ^ 2)

private theorem spectralProfile_radial {x y : Space3} (h : ‖x‖ = ‖y‖) :
    spectralProfile x = spectralProfile y := by rw [spectralProfile, spectralProfile, h]

private theorem spectralProfile_nonneg (x : Space3) : 0 ≤ spectralProfile x :=
  Real.smoothTransition.nonneg _

private theorem spectralProfile_contDiff : ContDiff ℝ ∞ spectralProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem spectralProfile_support : HasCompactSupport spectralProfile := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 1) ?_
  intro x hx
  by_contra h
  have hnorm : 1 < ‖x‖ := lt_of_not_ge (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using h)
  apply hx
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

private def profileIntegral : ℝ := ∫ x, spectralProfile x

private theorem profileIntegral_pos : 0 < profileIntegral := by
  have hzero : spectralProfile (0 : Space3) ≠ 0 := by simp [spectralProfile]
  exact spectralProfile_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    spectralProfile_support spectralProfile_nonneg hzero

private theorem integral_normalized : ∫ x, spectralProfile x / profileIntegral = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, ← profileIntegral, mul_inv_cancel₀ profileIntegral_pos.ne']

/-- A compactly supported, nonnegative radial density of integral one, as a
complex Schwartz function for the Fourier transform. -/
def bumpDensity : 𝓢(Space3, ℂ) :=
  ((profileIntegral⁻¹ : ℝ) • spectralProfile_support.toSchwartzMap
    spectralProfile_contDiff).postcompCLM Complex.ofRealCLM

private theorem bumpDensity_apply (x : Space3) :
    bumpDensity x = ((spectralProfile x / profileIntegral : ℝ) : ℂ) := by
  change ((profileIntegral⁻¹ * spectralProfile x : ℝ) : ℂ) = _
  rw [div_eq_mul_inv, mul_comm]

theorem bumpDensity_integral : ∫ x, bumpDensity x = 1 := by
  simp_rw [bumpDensity_apply]
  rw [integral_complex_ofReal, integral_normalized, Complex.ofReal_one]

theorem bumpDensity_compactSupport : HasCompactSupport (bumpDensity : Space3 → ℂ) := by
  apply spectralProfile_support.mono
  intro x hx
  by_contra h
  apply hx
  rw [bumpDensity_apply, Function.notMem_support.mp h, zero_div, Complex.ofReal_zero]

private theorem bumpDensity_integral_norm : ∫ x, ‖bumpDensity x‖ = 1 := by
  have hn (x : Space3) : ‖bumpDensity x‖ = spectralProfile x / profileIntegral := by
    rw [bumpDensity_apply, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (spectralProfile_nonneg x) profileIntegral_pos.le)]
  simpa only [hn] using integral_normalized

private def envelope : 𝓢(Space3, ℂ) := 𝓕 bumpDensity

private theorem envelope_radial {x y : Space3} (h : ‖x‖ = ‖y‖) :
    envelope x = envelope y := by
  let U : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - y))ᗮ.reflection
  have hxy : U x = y := Submodule.reflection_sub h
  have hdensity : (bumpDensity : Space3 → ℂ) ∘ U = bumpDensity := by
    funext z
    change bumpDensity (U z) = bumpDensity z
    rw [bumpDensity_apply, bumpDensity_apply, spectralProfile_radial (U.norm_map z)]
  have hcov := Real.fourier_comp_linearIsometry U (bumpDensity : Space3 → ℂ) x
  rw [hdensity, hxy] at hcov
  simpa only [envelope, SchwartzMap.fourier_coe] using hcov

private theorem envelope_zero : envelope 0 = 1 := by
  rw [envelope, SchwartzMap.fourier_coe, Real.fourier_eq']
  simpa only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] using bumpDensity_integral

private theorem envelope_norm_le_one (x : Space3) : ‖envelope x‖ ≤ 1 := by
  have h := SchwartzMap.norm_fourier_apply_le_toLp_one bumpDensity x
  simpa only [envelope, SchwartzMap.norm_toLp_one, bumpDensity_integral_norm] using h

private theorem envelope_ofReal_re (x : Space3) : ((envelope x).re : ℂ) = envelope x := by
  apply Complex.conj_eq_iff_re.mp
  have heven : envelope (-x) = envelope x := envelope_radial (norm_neg x)
  conv_rhs => rw [← heven]
  simp only [envelope, SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  simp only [bumpDensity_apply, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  ring_nf
  rw [Complex.ofReal_neg, neg_mul, neg_neg, mul_comm Complex.I _]
  ring

private def realEnvelope : 𝓢(Space3, ℝ) := envelope.postcompCLM Complex.reCLM

private def squareEnvelope : 𝓢(Space3, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) realEnvelope realEnvelope

private theorem squareEnvelope_apply (x : Space3) :
    squareEnvelope x = (envelope x).re ^ 2 := by
  simp [squareEnvelope, realEnvelope, SchwartzMap.pairing_apply_apply, pow_two]

private def densityConvolution : 𝓢(Space3, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bumpDensity bumpDensity

private theorem fourier_densityConvolution_apply (x : Space3) :
    𝓕 (densityConvolution : Space3 → ℂ) x = (envelope x) ^ 2 := by
  rw [← SchwartzMap.fourier_coe, densityConvolution, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply]
  simp [envelope, pow_two]

/-- The Fourier transform of the real squared envelope is exactly the
convolution of the normalized radial density with itself. -/
private theorem fourier_squareEnvelope :
    𝓕 (fun x : Space3 => (squareEnvelope x : ℂ)) = (densityConvolution : Space3 → ℂ) := by
  have hsquare : (fun x : Space3 => (squareEnvelope x : ℂ)) =
      𝓕 (densityConvolution : Space3 → ℂ) := by
    funext x
    rw [squareEnvelope_apply, Complex.ofReal_pow, envelope_ofReal_re,
      fourier_densityConvolution_apply]
  have heven : (fun x => 𝓕 (densityConvolution : Space3 → ℂ) (-x)) =
      𝓕 (densityConvolution : Space3 → ℂ) := by
    funext x
    simp only [fourier_densityConvolution_apply, envelope_radial (norm_neg x)]
  calc
    _ = 𝓕 (𝓕 (densityConvolution : Space3 → ℂ)) := congrArg FourierTransform.fourier hsquare
    _ = 𝓕⁻ (𝓕 (densityConvolution : Space3 → ℂ)) := by
      rw [Real.fourierInv_eq_fourier_comp_neg, heven]
    _ = _ := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe]
      simp

private theorem squareEnvelope_fourier_compactSupport :
    HasCompactSupport (𝓕 (fun x : Space3 => (squareEnvelope x : ℂ))) := by
  rw [fourier_squareEnvelope]
  change HasCompactSupport fun x : Space3 => densityConvolution x
  simp_rw [densityConvolution, SchwartzMap.convolution_apply]
  exact bumpDensity_compactSupport.convolution (ContinuousLinearMap.mul ℂ ℂ) bumpDensity_compactSupport

/-- The physical position bump for the radial delay design. -/
def compactFourierBump : Bump where
  g := squareEnvelope
  bounds x := by
    rw [squareEnvelope_apply]
    refine ⟨sq_nonneg _, ?_⟩
    have h : |(envelope x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (envelope_norm_le_one x)
    nlinarith [abs_nonneg (envelope x).re, sq_abs (envelope x).re]
  origin := by rw [squareEnvelope_apply, envelope_zero, Complex.one_re, one_pow]
  radial x y h := by simp only [squareEnvelope_apply, envelope_radial h]
  frequency := squareEnvelope_fourier_compactSupport

/-- The Fourier transform in `Bump.frequency` is the convolution of the
compactly supported probability density with itself. -/
theorem fourier_compactFourierBump :
    𝓕 (fun x : Space3 => (compactFourierBump.g x : ℂ)) =
      (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bumpDensity bumpDensity :
        Space3 → ℂ) :=
  fourier_squareEnvelope

end QG.Scalar.Scattering
