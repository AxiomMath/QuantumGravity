import QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowBasis

/-! Exact full-line and band-cut realizations of the transported spectrum. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private powerBplus_eq_fourier from QG.Scalar.BlackHoles.Records.Histories.PoweredInteriorPower
open private opticalTransportCorrection_smooth opticalTransportCorrection_support from
  QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalTransportSpectrum
open private optical_band_integrable optical_Bplus_add from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

variable {d : Mesh} {R : ℝ}

private def angularFrequencyScale : ℝ ≃L[ℝ] ℝ :=
  (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi)⁻¹
    (inv_ne_zero (by positivity))).toContinuousLinearEquiv

/-- The transported radial spectrum is Schwartz, including the
frequencies outside the original positive band. -/
theorem opticalTransportSpectrum_schwartz (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) :
    ∃ g : 𝓢(ℝ, ℂ), (g : Wave) = opticalTransportSpectrum a b f := by
  have hcorr : HasCompactSupport (opticalTransportCorrection a b f) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (opticalTransportCorrection_support a hR b f)
  let G := hcorr.toSchwartzMap (opticalTransportCorrection_smooth a hR b hf)
  let F := hf.2.1.toSchwartzMap (contDiff_infty.mpr hf.1)
  let A := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyScale (𝓕 G)
  refine ⟨F + (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ • A, ?_⟩
  funext q
  change f q + (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    (𝓕 G : 𝓢(ℝ, ℂ)) (angularFrequencyScale q) =
      f q + 𝓕 (opticalTransportCorrection a b f) (q / (2 * Real.pi)) / Real.sqrt (2 * Real.pi)
  rw [SchwartzMap.fourier_coe, div_eq_mul_inv]
  have hScale : angularFrequencyScale q = q * (2 * Real.pi)⁻¹ := by
    change (2 * Real.pi)⁻¹ * q = _
    ring
  rw [hScale]
  change f q + (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
      𝓕 (opticalTransportCorrection a b f) (q * (2 * Real.pi)⁻¹) = _
  rw [div_eq_mul_inv q, mul_comm]

/-- Each positive power of the literal plateau cutoff produces a smooth
positive-band wave, with no extension at frequency zero. -/
theorem opticalTransportSpectrum_cut_positiveBand (a : Aperture d R) (hR : 0 < R)
    (b : ℝ) {f : Wave} (hf : positiveBand f) {k : ℕ} (hk : 0 < k) :
    positiveBand (fun q => (a.η q : ℂ) ^ k * opticalTransportSpectrum a b f q) := by
  obtain ⟨g, hg⟩ := opticalTransportSpectrum_schwartz a hR b hf
  have hs : (tsupport fun q => (a.η q : ℂ) ^ k * opticalTransportSpectrum a b f q) ⊆ tsupport a.η := by
    apply closure_mono
    intro q hq hz
    exact hq (by simp [hz, Nat.ne_of_gt hk])
  have hI := hs.trans a.band.2.2.2
  refine ⟨fun n => ?_, isCompact_Icc.of_isClosed_subset isClosed_closure hI, fun q hq => ?_⟩
  · rw [← hg]
    exact ((Complex.ofRealCLM.contDiff.comp (a.band.1 n)).pow k).mul (g.smooth n)
  · exact (div_pos (div_pos d.positive.2.1 hR) (by norm_num)).trans_le (hI hq).1

/-- The angular-frequency convention is isometric on every Schwartz
spectrum for the full-line Lebesgue squared norm. -/
theorem opticalBplus_schwartz_plancherel (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun z => ‖Bplus (f : Wave) z‖ ^ 2) ∧
    (∫ z, ‖Bplus (f : Wave) z‖ ^ 2) = ∫ q, ‖f q‖ ^ 2 := by
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let F := (𝓕 f : 𝓢(ℝ, ℂ))
  have he : (fun z => ‖Bplus (f : Wave) z‖ ^ 2) = fun z => ‖F ((-τ⁻¹) * z)‖ ^ 2 / τ := by
    funext z
    rw [powerBplus_eq_fourier]
    dsimp only
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hτ.le, SchwartzMap.fourier_coe]
    have harg : -z / τ = -τ⁻¹ * z := by ring
    rw [harg]
  have hF : Integrable (fun z => ‖F z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm F.continuous.aestronglyMeasurable).mp (F.memLp 2 volume)
  have hs : -τ⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ.ne')
  rw [he]
  refine ⟨(hF.comp_smul hs).div_const τ, ?_⟩
  rw [integral_div, Measure.integral_comp_mul_left (fun y => ‖F y‖ ^ 2)]
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos hτ, smul_eq_mul, mul_comm τ,
    mul_div_cancel_right₀ _ hτ.ne']
  exact SchwartzMap.integral_norm_sq_fourier f

end QG.Scalar.Records
