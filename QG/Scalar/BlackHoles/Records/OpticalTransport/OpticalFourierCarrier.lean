import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureTransportL2
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalSpectrumPlancherel
import Mathlib.Analysis.Normed.Operator.Extend

/-! The angular-frequency Fourier map on the full physical Lebesgue
carrier, with the normalization of the original optical equations. -/

noncomputable section
open MeasureTheory Set FourierTransform
open scoped FourierTransform SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private powerBplus_eq_fourier from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns
open private opticalBplus_memLp opticalBplusLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport

local notation "WaveL2" => (ℝ →₂[volume] ℂ)
local notation "Sch" => 𝓢(ℝ, ℂ)

private def opticalFourierScale : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ (-(2 * Real.pi)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (by positivity)))).toContinuousLinearEquiv

private def opticalFourierOnSchwartz : Sch →L[ℂ] Sch :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ opticalFourierScale).comp (fourierCLM ℂ Sch)

private theorem opticalFourierOnSchwartz_apply (f : Sch) (x : ℝ) :
    opticalFourierOnSchwartz f x = Bplus (f : Wave) x := by
  rw [powerBplus_eq_fourier]
  change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    (𝓕 f : Sch) (-(2 * Real.pi)⁻¹ * x) = _
  have h : -(2 * Real.pi)⁻¹ * x = -x / (2 * Real.pi) := by ring
  rw [h, SchwartzMap.fourier_coe]
  exact (div_eq_inv_mul _ _).symm

private def opticalSchwartzEmbedding : Sch →L[ℂ] WaveL2 :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

private def opticalSchwartzTransform : Sch →L[ℂ] WaveL2 :=
  opticalSchwartzEmbedding.comp opticalFourierOnSchwartz

private theorem opticalSchwartzEmbedding_sq (f : Sch) :
    ‖opticalSchwartzEmbedding f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [(f.memLp 2 volume).coeFn_toLp] with p h
  change ‖(f.memLp 2 volume).toLp (f : Wave) p‖^2 = _
  rw [h]

private theorem opticalSchwartzTransform_isometry (f : Sch) :
    ‖opticalSchwartzTransform f‖ = ‖opticalSchwartzEmbedding f‖ := by
  have he : ‖opticalSchwartzTransform f‖^2 = ‖opticalSchwartzEmbedding f‖^2 := by
    change ‖opticalSchwartzEmbedding (opticalFourierOnSchwartz f)‖^2 = _
    rw [opticalSchwartzEmbedding_sq, opticalSchwartzEmbedding_sq]
    simpa only [opticalFourierOnSchwartz_apply] using (opticalBplus_schwartz_plancherel f).2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

private theorem opticalSchwartzEmbedding_dense : DenseRange opticalSchwartzEmbedding :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

/-- Positive angular-frequency Fourier synthesis on the entire square
integrable radial carrier. -/
def opticalFourierSynthesis : WaveL2 →ₗᵢ[ℂ] WaveL2 :=
  opticalSchwartzTransform.toLinearMap.extendOfIsometry
    (e := opticalSchwartzEmbedding.toLinearMap) opticalSchwartzEmbedding_dense
    opticalSchwartzTransform_isometry

theorem opticalFourierSynthesis_schwartz_ae (f : Sch) :
    (opticalFourierSynthesis (f.toLp 2) : Wave) =ᵐ[volume] Bplus (f : Wave) := by
  have he := opticalSchwartzTransform.toLinearMap.extendOfIsometry_eq
    (e := opticalSchwartzEmbedding.toLinearMap) opticalSchwartzEmbedding_dense
    opticalSchwartzTransform_isometry f
  change opticalFourierSynthesis (f.toLp 2) = (opticalFourierOnSchwartz f).toLp 2 at he
  rw [he]
  exact ((opticalFourierOnSchwartz f).memLp 2 volume).coeFn_toLp.mono fun x hx =>
    hx.trans (opticalFourierOnSchwartz_apply f x)

/-- The continuous synthesis specializes to the original positive-band
Fourier map on every prepared finite aperture column. -/
theorem opticalFourierSynthesis_radial (f : Wave) (hf : positiveBand f) :
    opticalFourierSynthesis (radialLp hf) = opticalBplusLp hf := by
  let g := hf.2.1.toSchwartzMap (contDiff_infty.mpr hf.1)
  have he : g.toLp 2 = radialLp hf := Lp.ext
    ((g.memLp 2 volume).coeFn_toLp.trans (radialLp_ae hf).symm)
  rw [← he]
  exact Lp.ext ((opticalFourierSynthesis_schwartz_ae g).trans
    (opticalBplus_memLp hf).coeFn_toLp.symm)

variable {d : Mesh} {R : ℝ}

/-- The exact uncut transported spectrum on the original radial carrier. -/
def opticalTransportSpectrumLp (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) : WaveL2 :=
  let h := opticalTransportSpectrum_schwartz a hR b hf
  h.choose.toLp 2

theorem opticalTransportSpectrumLp_ae (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) :
    (opticalTransportSpectrumLp a hR b hf : Wave) =ᵐ[volume] opticalTransportSpectrum a b f := by
  let h := opticalTransportSpectrum_schwartz a hR b hf
  exact (h.choose.memLp 2 volume).coeFn_toLp.trans (ae_of_all _ (congrFun h.choose_spec))

/-- The Fourier map sends the full transported spectrum to the same
strongly differentiable full-line half-density trajectory. -/
theorem opticalFourierSynthesis_transport (a : Aperture d R) (hR : 0 < R) (b : ℝ)
    {f : Wave} (hf : positiveBand f) :
    opticalFourierSynthesis (opticalTransportSpectrumLp a hR b hf) = opticalPullbackLp a hR hf b := by
  let h := opticalTransportSpectrum_schwartz a hR b hf
  refine Lp.ext ((opticalFourierSynthesis_schwartz_ae h.choose).trans ?_)
  rw [h.choose_spec, (opticalTransportSpectrum_Bplus a hR b hf).2]
  exact (opticalPullbackLp_ae a hR hf b).symm

end QG.Scalar.Records
