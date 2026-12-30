import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowSpectrum
import QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy

/-! Pointwise representatives of the exact launch and receive aperture. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical InnerProductSpace ComplexConjugate FourierTransform

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.RelayBank

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}
local notation "WaveL2" => (ℝ →₂[volume] ℂ)

open private openingSpatial radialMask_ae openingDistanceWindow_subset from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowSpectrum
open private apertureNormalizer weighted_aperture_integrable conj_apertureNormalizer
  Bplus_cut_eq_integral continuous_Bplus_integrable from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureOperator
open private compact_fourier_contDiff fourier_eq_oscillatory aperture_cut_tsupport from
  QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureImage

private def openingProfile (L : Route t) (y : ℝ) (f : Wave) : Wave :=
  (openingDistanceWindow d R y).indicator (Bplus (fun k => (L.slit.η k : ℂ) * f k))

private theorem openingSpatial_ae (L : Route t) (hR : 0 < R) {y : ℝ}
    (hy : y ∈ Icc (1 : ℝ) 4) (f : WaveL2) :
    ⇑(openingSpatial L y f) =ᵐ[volume] openingProfile L y f := by
  filter_upwards [radialMask_ae (openingDistanceWindow d R y) measurableSet_Ioc
    (apertureSpatialRestriction L.slit f), apertureSpatialRestriction_apply_ae L.slit f]
    with x hmask hband
  rw [show openingSpatial L y f x = _ from hmask]
  by_cases hx : x ∈ openingDistanceWindow d R y
  · rw [openingProfile, indicator_of_mem hx, indicator_of_mem hx, hband, apertureSpatialWave,
      indicator_of_mem (openingDistanceWindow_subset hR hy hx)]
  · rw [openingProfile, indicator_of_notMem hx, indicator_of_notMem hx]

private theorem openingProfile_integrable (L : Route t) (y : ℝ) {f : Wave}
    (hf : MemLp f 2 volume) : Integrable (openingProfile L y f) := by
  have hc := continuous_Bplus_integrable (aperture_cut_integrable L.slit hf)
  exact (integrable_indicator_iff measurableSet_Ioc).2
    (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private theorem openingProfile_compact (L : Route t) (y : ℝ) (f : Wave) :
    HasCompactSupport (openingProfile L y f) := by
  apply isCompact_Icc.of_isClosed_subset isClosed_closure
    (show tsupport (openingProfile L y f) ⊆ Icc ((y - 0.1) * Lw d R) ((y + 0.1) * Lw d R) from ?_)
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  by_contra hn
  exact hx (indicator_of_notMem (fun hi => hn (Ioc_subset_Icc_self hi)) _)

private theorem openingWindow_fourier (L : Route t) (hR : 0 < R) (y : ℝ) (f : Wave) :
    QG.Canonical.RelayBank.window L y f = fun k => (L.slit.η k : ℂ) *
      (𝓕 (openingProfile L y f) (k / (2 * Real.pi)) / apertureNormalizer) := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hI : (y - 0.1) * Lw d R ≤ (y + 0.1) * Lw d R :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  funext k
  rw [fourier_eq_oscillatory]
  unfold QG.Canonical.RelayBank.window
  rw [intervalIntegral.integral_of_le hI]
  unfold apertureNormalizer
  rw [mul_div_assoc]
  congr 2
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (openingDistanceWindow d R y).indicator _ x = _ * (openingDistanceWindow d R y).indicator _ x
  by_cases hx : x ∈ openingDistanceWindow d R y
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, mul_zero]

/-- The literal sharp-window return has a smooth positive-band representative
for every radial L² input. -/
theorem openingWindow_positiveBand (L : Route t) (hR : 0 < R) (y : ℝ) {f : Wave}
    (hf : MemLp f 2 volume) : positiveBand (QG.Canonical.RelayBank.window L y f) := by
  rw [openingWindow_fourier L hR]
  have hts := (aperture_cut_tsupport L.slit
    (fun k => 𝓕 (openingProfile L y f) (k / (2 * Real.pi)) / apertureNormalizer)).trans L.slit.band.2.2.2
  refine ⟨fun n => ?_, isCompact_Icc.of_isClosed_subset isClosed_closure hts, fun k hk => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (L.slit.band.1 n)).mul
      (((compact_fourier_contDiff (openingProfile_integrable L y hf) (openingProfile_compact L y f) n).comp
        (contDiff_id.div_const _)).div_const _)
  · exact (div_pos (div_pos d.positive.2.1 hR) (by norm_num)).trans_le (hts hk).1

private theorem openingWindow_eq_kernel_integral (L : Route t) (hR : 0 < R) (y : ℝ) (f : Wave) (k : ℝ) :
    QG.Canonical.RelayBank.window L y f k = ∫ x, apertureKernel L.slit x k * openingProfile L y f x := by
  rw [openingWindow_fourier L hR]
  dsimp only
  rw [fourier_eq_oscillatory, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by unfold apertureKernel; ring

private theorem openingWindow_pairing (L : Route t) (hR : 0 < R) (y : ℝ) (f g : WaveL2) :
    (∫ k, conj (g k) * QG.Canonical.RelayBank.window L y f k) =
      ∫ x, conj (openingProfile L y g x) * openingProfile L y f x := by
  let z := openingProfile L y f
  let p : ℝ → ℝ → ℂ := fun k x => conj (g k) * (apertureKernel L.slit x k * z x)
  have hz := openingProfile_integrable L y (Lp.memLp f)
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (g p.1)) (volume.prod volume) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).comp_fst
  have hkm : AEStronglyMeasurable (fun p : ℝ × ℝ => apertureKernel L.slit p.2 p.1) (volume.prod volume) :=
    ((apertureKernel_continuous L.slit).comp continuous_swap).aestronglyMeasurable
  have hi : Integrable (Function.uncurry p) (volume.prod volume) := by
    have hg := (weighted_aperture_integrable L.slit g).norm.div_const ‖apertureNormalizer‖
    refine (hg.mul_prod hz.norm).mono' (hgm.mul (hkm.mul hz.aestronglyMeasurable.comp_snd))
      (ae_of_all _ fun p => ?_)
    change ‖conj (g p.1) * (apertureKernel L.slit p.2 p.1 * z p.2)‖ ≤
      ‖(L.slit.η p.1 : ℂ) * g p.1‖ / ‖apertureNormalizer‖ * ‖z p.2‖
    rw [norm_mul, Complex.norm_conj, norm_mul, apertureKernel_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (L.slit.band.2.1 p.1).1]
    exact le_of_eq (by ring)
  calc
    _ = ∫ k, ∫ x, p k x := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        dsimp [p, z]
        rw [openingWindow_eq_kernel_integral L hR, integral_const_mul]
    _ = ∫ x, ∫ k, p k x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ k, p k x) = conj (openingProfile L y g x) * z x
      by_cases hx : x ∈ openingDistanceWindow d R y
      · calc
          _ = ∫ k, conj (conj (apertureKernel L.slit x k) * g k) * z x := by
            apply integral_congr_ae
            exact ae_of_all _ fun k => by simp only [p, map_mul, Complex.conj_conj]; ring
          _ = _ := by
            rw [integral_mul_const, integral_conj, openingProfile, indicator_of_mem hx, Bplus_cut_eq_integral]
      · have hzero : z x = 0 := indicator_of_notMem hx _
        simp only [p, hzero, mul_zero, integral_zero]

/-- The compact operator agrees almost everywhere with the exact sharp
return used in the canonical opening certificate. -/
theorem openingWindowOperator_apply_ae (L : Route t) (hR : 0 < R) {y : ℝ}
    (hy : y ∈ Icc (1 : ℝ) 4) (f : WaveL2) :
    ⇑(openingWindowOperator L y f) =ᵐ[volume] QG.Canonical.RelayBank.window L y f := by
  have hb := openingWindow_positiveBand L hR y (Lp.memLp f)
  have he : openingWindowOperator L y f = radialLp hb := by
    apply ext_inner_left ℂ
    intro g
    rw [openingWindowOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    calc
      _ = ∫ x, conj (openingProfile L y g x) * openingProfile L y f x := by
        apply integral_congr_ae
        filter_upwards [openingSpatial_ae L hR hy g, openingSpatial_ae L hR hy f] with x hg hf
        rw [RCLike.inner_apply', hg, hf]
      _ = ∫ k, conj (g k) * QG.Canonical.RelayBank.window L y f k := (openingWindow_pairing L hR y f g).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [radialLp_ae hb] with k hk
        rw [RCLike.inner_apply', hk]
  rw [he]
  exact radialLp_ae hb

end QG.Scalar.Records
