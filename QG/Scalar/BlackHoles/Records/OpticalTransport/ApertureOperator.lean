import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureImage
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The driven aperture as the adjoint-square of a bounded spatial restriction. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

variable {d : Mesh} {R : ℝ}

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

def apertureSpatialWindow (d : Mesh) (R : ℝ) : Set ℝ :=
  Ioc (Lw d R / 2) (6 * Lw d R)

private def apertureNormalizer : ℂ := Real.sqrt (2 * Real.pi)

private theorem conj_apertureNormalizer : conj apertureNormalizer = apertureNormalizer :=
  Complex.conj_ofReal _

private theorem conj_cis_eq (x : ℝ) : conj (cis x) = cis (-x) := by
  simp only [cis, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul, mul_neg]

private theorem norm_cis_eq (x : ℝ) : ‖cis x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal x

/-- The kernel of the return integral, before the spatial indicator. -/
def apertureKernel (a : Aperture d R) (x k : ℝ) : ℂ :=
  (a.η k : ℂ) * cis (-k * x) / apertureNormalizer

theorem apertureKernel_continuous (a : Aperture d R) :
    Continuous (fun p : ℝ × ℝ => apertureKernel a p.1 p.2) := by
  have hη : Continuous (fun k => (a.η k : ℂ)) :=
    Complex.continuous_ofReal.comp (a.band.1 0).continuous
  unfold apertureKernel
  exact ((hη.comp continuous_snd).mul (by unfold cis; fun_prop)).div_const _

theorem apertureKernel_support (a : Aperture d R) (x : ℝ) :
    tsupport (apertureKernel a x) ⊆ tsupport a.η := by
  apply closure_mono
  intro k hk
  change a.η k ≠ 0
  intro hz
  exact hk (by simp [apertureKernel, hz])

theorem apertureKernel_memLp (a : Aperture d R) (x : ℝ) :
    MemLp (apertureKernel a x) 2 volume := by
  have hc : Continuous (apertureKernel a x) :=
    (apertureKernel_continuous a).comp (continuous_const.prodMk continuous_id)
  exact hc.memLp_of_hasCompactSupport (isCompact_Icc.of_isClosed_subset isClosed_closure
    ((apertureKernel_support a x).trans a.band.2.2.2))

def kernelLp (a : Aperture d R) (x : ℝ) : WaveL2 :=
  (apertureKernel_memLp a x).toLp (apertureKernel a x)

theorem kernelLp_ae (a : Aperture d R) (x : ℝ) :
    ⇑(kernelLp a x) =ᵐ[volume] apertureKernel a x :=
  (apertureKernel_memLp a x).coeFn_toLp

theorem apertureKernel_norm (a : Aperture d R) (x k : ℝ) :
    ‖apertureKernel a x k‖ = a.η k / ‖apertureNormalizer‖ := by
  rw [apertureKernel, norm_div, norm_mul, norm_cis_eq, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (a.band.2.1 k).1]

theorem kernelLp_norm_le (a : Aperture d R) (x : ℝ) :
    ‖kernelLp a x‖ ≤ ‖kernelLp a 0‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [kernelLp_ae a x, kernelLp_ae a 0] with k hx h0
  rw [hx, h0, apertureKernel_norm, apertureKernel_norm]

/-- The pointwise spatial wave used by the bounded aperture restriction. -/
def apertureSpatialWave (a : Aperture d R) (f : Wave) : Wave :=
  (apertureSpatialWindow d R).indicator (Bplus (fun k => (a.η k : ℂ) * f k))

private theorem Bplus_cut_eq_integral (a : Aperture d R) (f : Wave) (x : ℝ) :
    Bplus (fun k => (a.η k : ℂ) * f k) x =
      ∫ k, conj (apertureKernel a x k) * f k := by
  change (∫ k, cis (x * k) * ((a.η k : ℂ) * f k)) / apertureNormalizer = _
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun k => by
    simp only [apertureKernel, map_div₀, map_mul, Complex.conj_ofReal, conj_cis_eq,
      neg_mul, neg_neg, conj_apertureNormalizer]
    rw [mul_comm k x]
    ring

theorem Bplus_cut_eq_inner (a : Aperture d R) (f : WaveL2) (x : ℝ) :
    Bplus (fun k => (a.η k : ℂ) * f k) x = ⟪kernelLp a x, f⟫_ℂ := by
  rw [Bplus_cut_eq_integral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [kernelLp_ae a x] with k hk
  rw [RCLike.inner_apply', hk]

private theorem apertureSpatialWave_norm_le (a : Aperture d R) (f : WaveL2) (x : ℝ) :
    ‖apertureSpatialWave a f x‖ ≤ ‖kernelLp a 0‖ * ‖f‖ *
      ‖(apertureSpatialWindow d R).indicator (fun _ => (1 : ℂ)) x‖ := by
  unfold apertureSpatialWave
  by_cases hx : x ∈ apertureSpatialWindow d R
  · rw [indicator_of_mem hx, indicator_of_mem hx, norm_one, mul_one, Bplus_cut_eq_inner]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (kernelLp_norm_le a x) (norm_nonneg _))
  · simp only [indicator_of_notMem hx, norm_zero, mul_zero, le_rfl]

private theorem weighted_aperture_integrable (a : Aperture d R) (f : WaveL2) :
    Integrable (fun k => (a.η k : ℂ) * f k) :=
  aperture_cut_integrable a (Lp.memLp f)

private theorem continuous_Bplus_integrable {f : Wave} (hf : Integrable f) : Continuous (Bplus f) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  unfold Bplus
  refine Continuous.div_const (continuous_of_dominated
    (bound := fun p => ‖f p‖) ?_ ?_ hf.norm ?_) _
  · intro x
    exact (hcis.comp (by fun_prop)).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun p => by simp only [norm_mul, norm_cis_eq, one_mul, le_rfl]
  · exact ae_of_all _ fun p => (hcis.comp (by fun_prop)).mul continuous_const

theorem apertureSpatialWindow_measurable (d : Mesh) (R : ℝ) :
    MeasurableSet (apertureSpatialWindow d R) := measurableSet_Ioc

theorem apertureSpatialWindow_measure_ne_top (d : Mesh) (R : ℝ) :
    volume (apertureSpatialWindow d R) ≠ ⊤ :=
  ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne

def spatialWindowOne (d : Mesh) (R : ℝ) : WaveL2 :=
  indicatorConstLp 2 (apertureSpatialWindow_measurable d R)
    (apertureSpatialWindow_measure_ne_top d R) 1

theorem spatialWindowOne_ae (d : Mesh) (R : ℝ) :
    ⇑(spatialWindowOne d R) =ᵐ[volume] (apertureSpatialWindow d R).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

private theorem apertureSpatialWave_memLp (a : Aperture d R) (f : WaveL2) :
    MemLp (apertureSpatialWave a f) 2 volume := by
  refine (Lp.memLp (spatialWindowOne d R)).of_le_mul
    (c := ‖kernelLp a 0‖ * ‖f‖)
    ((continuous_Bplus_integrable (weighted_aperture_integrable a f)).aestronglyMeasurable.indicator
      (apertureSpatialWindow_measurable d R)) ?_
  filter_upwards [spatialWindowOne_ae d R] with x hx
  rw [hx]
  exact apertureSpatialWave_norm_le a f x

private def apertureSpatialLp (a : Aperture d R) (f : WaveL2) : WaveL2 :=
  (apertureSpatialWave_memLp a f).toLp (apertureSpatialWave a f)

private theorem apertureSpatialLp_ae (a : Aperture d R) (f : WaveL2) :
    ⇑(apertureSpatialLp a f) =ᵐ[volume] apertureSpatialWave a f :=
  (apertureSpatialWave_memLp a f).coeFn_toLp

private def apertureSpatialLinear (a : Aperture d R) : WaveL2 →ₗ[ℂ] WaveL2 where
  toFun := apertureSpatialLp a
  map_add' f g := by
    apply Lp.ext
    filter_upwards [apertureSpatialLp_ae a (f + g), apertureSpatialLp_ae a f,
      apertureSpatialLp_ae a g, Lp.coeFn_add (apertureSpatialLp a f) (apertureSpatialLp a g)]
      with x hfg hf hg ha
    rw [hfg, ha]
    change apertureSpatialWave a (⇑(f + g)) x = apertureSpatialLp a f x + apertureSpatialLp a g x
    rw [hf, hg]
    unfold apertureSpatialWave
    by_cases hx : x ∈ apertureSpatialWindow d R
    · simp only [indicator_of_mem hx, Bplus_cut_eq_inner, inner_add_right]
    · simp only [indicator_of_notMem hx, add_zero]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [apertureSpatialLp_ae a (c • f), apertureSpatialLp_ae a f,
      Lp.coeFn_smul c (apertureSpatialLp a f)] with x hcf hf hs
    rw [RingHom.id_apply, hcf, hs]
    change apertureSpatialWave a (⇑(c • f)) x = c • apertureSpatialLp a f x
    rw [hf]
    unfold apertureSpatialWave
    by_cases hx : x ∈ apertureSpatialWindow d R
    · simp only [indicator_of_mem hx, Bplus_cut_eq_inner, inner_smul_right, smul_eq_mul]
    · simp only [indicator_of_notMem hx, smul_zero]

/-- The bounded map obtained by restricting the band-filtered inverse transform
to the aperture's spatial window. -/
def apertureSpatialRestriction (a : Aperture d R) : WaveL2 →L[ℂ] WaveL2 :=
  (apertureSpatialLinear a).mkContinuous (‖kernelLp a 0‖ * ‖spatialWindowOne d R‖) (by
    intro f
    change ‖apertureSpatialLp a f‖ ≤ _
    rw [mul_right_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [apertureSpatialLp_ae a f, spatialWindowOne_ae d R] with x hf hw
    rw [hf, hw]
    exact apertureSpatialWave_norm_le a f x)

theorem apertureSpatialRestriction_apply_ae (a : Aperture d R) (f : WaveL2) :
    ⇑(apertureSpatialRestriction a f) =ᵐ[volume] apertureSpatialWave a f :=
  apertureSpatialLp_ae a f

/-- The restricted wave is given by the conjugate of the return kernel. -/
theorem apertureSpatialWave_eq_integral (a : Aperture d R) (f : Wave) :
    apertureSpatialWave a f =
      (apertureSpatialWindow d R).indicator (fun x => ∫ k, conj (apertureKernel a x k) * f k) := by
  have h : Bplus (fun k => (a.η k : ℂ) * f k) =
      fun x => ∫ k, conj (apertureKernel a x k) * f k :=
    funext (Bplus_cut_eq_integral a f)
  rw [apertureSpatialWave, h]

private theorem apertureSpatialWave_integrable (a : Aperture d R) (f : WaveL2) :
    Integrable (apertureSpatialWave a f) :=
  memLp_one_iff_integrable.1 ((apertureSpatialWave_memLp a f).mono_exponent_of_measure_support_ne_top
    (fun _ hx => indicator_of_notMem hx _) (apertureSpatialWindow_measure_ne_top d R) one_le_two)

private theorem aperture_eq_kernel_integral (a : Aperture d R) (hR : 0 < R) (f : Wave) (k : ℝ) :
    aperture a f k = ∫ x, apertureKernel a x k * apertureSpatialWave a f x := by
  let y : Wave := Bplus (fun k => (a.η k : ℂ) * f k)
  let I := apertureSpatialWindow d R
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hinterval : Lw d R / 2 ≤ 6 * Lw d R := by linarith
  have hrestrict : (fun x => apertureKernel a x k * I.indicator y x) =
      I.indicator (fun x => apertureKernel a x k * y x) := by
    funext x
    by_cases hx : x ∈ I
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, mul_zero]
  change (a.η k : ℂ) * ((∫ x in Lw d R / 2..6 * Lw d R, cis (-k * x) * y x) /
    apertureNormalizer) = ∫ x, apertureKernel a x k * I.indicator y x
  rw [hrestrict, integral_indicator (apertureSpatialWindow_measurable d R),
    intervalIntegral.integral_of_le hinterval, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (a.η k : ℂ) * (cis (-k * x) * y x / apertureNormalizer) = apertureKernel a x k * y x
    unfold apertureKernel
    ring

private theorem aperture_pairing (a : Aperture d R) (hR : 0 < R) (f g : WaveL2) :
    (∫ k, conj (g k) * aperture a f k) =
      ∫ x, conj (apertureSpatialWave a g x) * apertureSpatialWave a f x := by
  let z := apertureSpatialWave a f
  let integrand : ℝ → ℝ → ℂ := fun k x => conj (g k) * (apertureKernel a x k * z x)
  have hz := apertureSpatialWave_integrable a f
  have hgm : AEStronglyMeasurable (fun p : ℝ × ℝ => conj (g p.1)) (volume.prod volume) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g).comp_fst
  have hkm : AEStronglyMeasurable (fun p : ℝ × ℝ => apertureKernel a p.2 p.1) (volume.prod volume) :=
    ((apertureKernel_continuous a).comp continuous_swap).aestronglyMeasurable
  have hint : Integrable (Function.uncurry integrand) (volume.prod volume) := by
    have hg := (weighted_aperture_integrable a g).norm.div_const ‖apertureNormalizer‖
    refine (hg.mul_prod hz.norm).mono' (hgm.mul (hkm.mul hz.aestronglyMeasurable.comp_snd))
      (ae_of_all _ fun p => ?_)
    change ‖conj (g p.1) * (apertureKernel a p.2 p.1 * z p.2)‖ ≤
      ‖(a.η p.1 : ℂ) * g p.1‖ / ‖apertureNormalizer‖ * ‖z p.2‖
    rw [norm_mul, Complex.norm_conj, norm_mul, apertureKernel_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (a.band.2.1 p.1).1]
    exact le_of_eq (by ring)
  calc
    (∫ k, conj (g k) * aperture a f k) = ∫ k, ∫ x, integrand k x := by
      apply integral_congr_ae
      exact ae_of_all _ fun k => by
        change conj (g k) * aperture a f k =
          ∫ x, conj (g k) * (apertureKernel a x k * z x)
        rw [aperture_eq_kernel_integral a hR, integral_const_mul]
    _ = ∫ x, ∫ k, integrand k x := integral_integral_swap hint
    _ = ∫ x, conj (apertureSpatialWave a g x) * z x := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ k, integrand k x) = conj (apertureSpatialWave a g x) * z x
      by_cases hx : x ∈ apertureSpatialWindow d R
      · calc
          (∫ k, integrand k x) =
              ∫ k, conj (conj (apertureKernel a x k) * g k) * z x := by
            apply integral_congr_ae
            exact ae_of_all _ fun k => by
              simp only [integrand, map_mul, Complex.conj_conj]
              ring
          _ = conj (apertureSpatialWave a g x) * z x := by
            rw [integral_mul_const, integral_conj, apertureSpatialWave_eq_integral a g,
              indicator_of_mem hx]
      · have hz₀ : z x = 0 := indicator_of_notMem hx _
        simp only [integrand, hz₀, mul_zero, integral_zero]

/-- The aperture on complex L² is the adjoint-square of spatial restriction. -/
def apertureOperator (a : Aperture d R) : WaveL2 →L[ℂ] WaveL2 :=
  (apertureSpatialRestriction a).adjoint.comp (apertureSpatialRestriction a)

/-- The adjoint-square agrees almost everywhere with the pointwise aperture. -/
theorem apertureOperator_apply_ae (a : Aperture d R) (hR : 0 < R) (f : WaveL2) :
    ⇑(apertureOperator a f) =ᵐ[volume] aperture a f := by
  have hb := aperture_positiveBand a hR (Lp.memLp f)
  let y : WaveL2 := ((hb.1 0).continuous.memLp_of_hasCompactSupport hb.2.1).toLp (aperture a f)
  have hy : ⇑y =ᵐ[volume] aperture a f := MemLp.coeFn_toLp _
  have heq : apertureOperator a f = y := by
    apply ext_inner_left ℂ
    intro g
    rw [apertureOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      L2.inner_def, L2.inner_def]
    calc
      (∫ x, ⟪apertureSpatialRestriction a g x, apertureSpatialRestriction a f x⟫_ℂ) =
          ∫ x, conj (apertureSpatialWave a g x) * apertureSpatialWave a f x := by
        apply integral_congr_ae
        filter_upwards [apertureSpatialRestriction_apply_ae a g,
          apertureSpatialRestriction_apply_ae a f] with x hg hf
        rw [RCLike.inner_apply', hg, hf]
      _ = ∫ k, conj (g k) * aperture a f k := (aperture_pairing a hR f g).symm
      _ = ∫ k, ⟪g k, y k⟫_ℂ := by
        apply integral_congr_ae
        filter_upwards [hy] with k hk
        rw [RCLike.inner_apply', hk]
  rw [heq]
  exact hy

theorem apertureOperator_quadratic (a : Aperture d R) (f : WaveL2) :
    (⟪f, apertureOperator a f⟫_ℂ).re = ‖apertureSpatialRestriction a f‖ ^ 2 :=
  ((apertureSpatialRestriction a).apply_norm_sq_eq_inner_adjoint_right f).symm

end QG.Scalar.Records
