import QG.Scalar.Measurements.Area.Traces.Modes
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureOffsetScreen
import QG.Scalar.Fields.Occupation.SpatialPair
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Smoothing compact real offsets in the physical momentum measure. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ContDiff Convolution FourierTransform Pointwise

namespace QG.Scalar.Measurements.Area.Cone

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Fields

open private toLp_norm_sq from QG.Scalar.Fields.Occupation.SpatialPair
open private chiralCompactFourier_eq_transform1 from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureChiralLogitScalar
open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
open private radialScale radialScale_sq from QG.Scalar.Measurements.Area.Traces.Modes

open private transform1_integrable_eq wave wave_norm wave_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleProfileGram
open private transform1_of_integrable_continuous from QG.Scalar.Measurements.Area.Multipoles.DipoleReconstruction

private def smoothingBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨((n : ℝ) + 3)⁻¹, ((n : ℝ) + 2)⁻¹, by positivity,
    (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)⟩

private def average (n : ℕ) := (smoothingBump n).normed volume

private def multiplier (n : ℕ) (p : ℝ) : ℂ :=
  ∫ t, wave p t * (average n t : ℂ)

private theorem multiplier_norm (n : ℕ) (p : ℝ) : ‖multiplier n p‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    average, abs_of_nonneg ((smoothingBump n).nonneg_normed _)]
  exact (smoothingBump n).integral_normed.le

private theorem multiplier_tendsto (p : ℝ) : Tendsto (fun n => multiplier n p) atTop (𝓝 1) := by
  have hb : Tendsto (fun n => (smoothingBump n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hb
    ((wave_continuous p).comp continuous_neg) 0
  have h0 : (wave p ∘ Neg.neg) 0 = 1 := by simp [wave, cis]
  rw [h0] at h
  refine h.congr fun n => ?_
  rw [multiplier, convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    change average n t • wave p (-(0-t)) = _
    rw [zero_sub, neg_neg, Complex.real_smul, mul_comm]

private theorem fourier_as_wave {f : ℝ → ℝ} (p : ℝ) :
    𝓕 (fun t => (f t : ℂ)) (p/(2*Real.pi)) = ∫ t, wave p t * (f t : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    have he : -2 * Real.pi * t * (p/(2*Real.pi)) = -p*t := by field_simp
    simp only [he, wave, cis, smul_eq_mul, mul_comm Complex.I]

private theorem multiplier_continuous (n : ℕ) : Continuous (multiplier n) := by
  have h : Integrable (average n) := (smoothingBump n).integrable_normed
  have he : multiplier n = fun p => transform1 (average n) p * Real.sqrt (2*Real.pi) := by
    funext p
    rw [transform1_integrable_eq h, div_mul_cancel₀ _ (by exact_mod_cast (by positivity : Real.sqrt (2*Real.pi) ≠ 0))]
    rfl
  rw [he]
  exact (transform1_of_integrable_continuous h).mul continuous_const

private def smoothAverage (n : ℕ) (f : ℝ → ℝ) :=
  average n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

private theorem smoothAverage_contDiff (n : ℕ) {f : ℝ → ℝ} (hf : Integrable f) :
    ContDiff ℝ ∞ (smoothAverage n f) :=
  (smoothingBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (smoothingBump n).contDiff_normed hf.locallyIntegrable

private theorem smoothAverage_support (n : ℕ) {f : ℝ → ℝ} {b : ℝ}
    (hf : support f ⊆ Icc 0 b) :
    tsupport (smoothAverage n f) ⊆ Icc (-(1/2 : ℝ)) (b+1/2) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := support_convolution_subset
    (ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (f := average n) (g := f) hx
  rw [average, (smoothingBump n).support_normed_eq] at hu
  have h : |u| < (1/2 : ℝ) := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    exact hu.trans_le (by
      change ((n : ℝ)+2)⁻¹ ≤ 1/2
      rw [one_div]
      exact (inv_le_inv₀ (by positivity) (by norm_num)).2 (by linarith))
  exact ⟨by linarith [(abs_lt.mp h).1, (hf hv).1], by linarith [(abs_lt.mp h).2, (hf hv).2]⟩

private theorem smoothAverage_transform (n : ℕ) {f : ℝ → ℝ} (hf : Integrable f) (p : ℝ) :
    transform1 (smoothAverage n f) p = multiplier n p * transform1 f p := by
  have ha : Integrable (average n) := (smoothingBump n).integrable_normed
  have h : Integrable (smoothAverage n f) := ha.integrable_convolution _ hf
  have hC : (fun t => (smoothAverage n f t : ℂ)) =
      ((fun t => (average n t : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] fun t => (f t : ℂ)) := by
    funext t
    simp [smoothAverage, convolution_def, ← integral_complex_ofReal]
  have h1 : Integrable (fun t => (average n t : ℂ)) := Complex.ofRealCLM.integrable_comp ha
  have h2 : Integrable (fun t => (f t : ℂ)) := Complex.ofRealCLM.integrable_comp hf
  rw [transform1_integrable_eq h, transform1_integrable_eq hf, ← fourier_as_wave, hC,
    Real.fourier_mul_convolution_eq h1 h2, fourier_as_wave, fourier_as_wave, mul_div_assoc]
  rfl

private theorem multiplier_approximation (v : AreaRadialLp) :
    ∃ w : ℕ → AreaRadialLp, Tendsto w atTop (𝓝 v) ∧
      ∀ n, w n =ᵐ[areaRadialMeasure] fun p => multiplier n (2*p.val) * v p := by
  let f (n : ℕ) (p : Ioi (0 : ℝ)) := multiplier n (2*p.val) * v p
  have hv := Lp.memLp v
  have hle (n : ℕ) (p : Ioi (0 : ℝ)) : ‖f n p‖ ≤ ‖v p‖ := by
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (multiplier_norm _ _)
  have hmem (n : ℕ) : MemLp (f n) 2 areaRadialMeasure := by
    have h : Continuous (fun p : Ioi (0 : ℝ) => multiplier n (2*p.val)) :=
      (multiplier_continuous n).comp (continuous_const.mul continuous_subtype_val)
    exact hv.norm.mono' (h.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (ae_of_all _ (hle n))
  refine ⟨fun n => (hmem n).toLp _, ?_, fun n => (hmem n).coeFn_toLp⟩
  let g (n : ℕ) := f n - (v : Ioi (0 : ℝ) → ℂ)
  have hlim : Tendsto (fun n => ∫ p, ‖g n p‖ ^ 2 ∂areaRadialMeasure) atTop (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := areaRadialMeasure) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun p => 4 * ‖v p‖^2)
      (fun n => ((hmem n).sub hv).norm.integrable_sq.aestronglyMeasurable)
      (hv.norm.integrable_sq.const_mul 4) (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ (‖v p‖ + ‖v p‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hle n p) le_rfl)) 2
        _ = _ := by ring
    · have h : Tendsto (fun n => g n p) atTop (𝓝 0) := by
        simpa only [g, f, Pi.sub_apply, one_mul, sub_self] using
          ((multiplier_tendsto (2*p.val)).mul_const (v p)).sub_const (v p)
      simpa using h.norm.pow 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [Function.comp_apply, ← toLp_norm_sq ((hmem n).sub hv), Real.sqrt_sq (norm_nonneg _),
    MemLp.toLp_sub (hmem n) hv, Lp.toLp_coeFn v hv]

/-- Approximation in the physical radial norm by compactly supported
smooth offsets. The change of radius doubles the Fourier argument and
the offset support. -/
theorem exists_offset_approximation (c : Constants) {u : ℝ → ℝ}
    {b : ℝ} (hb : 0 < b) (hu : Integrable u) (hs : support u ⊆ Icc 0 b)
    {v : AreaRadialLp} (hv : v =ᵐ[areaRadialMeasure] fun p =>
      ((4*p.val/Real.sqrt (2*c.hbar*p.val) : ℝ) : ℂ) * transform1 u (2*p.val)) :
    ∃ w : ℕ → AreaRadialLp, Tendsto w atTop (𝓝 v) ∧
      ∀ n, ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
        tsupport q ⊆ Ioo (-2) (2*b+2) ∧
        w n =ᵐ[areaRadialMeasure] fun p => (Real.sqrt (2*p.val/c.hbar) : ℂ) *
          areaEnclosureCompactFourier (-2) (2*b+2) (fun r => (q r : ℂ)) p.val := by
  obtain ⟨w, hw, hw'⟩ := multiplier_approximation v
  refine ⟨w, hw, fun n => ?_⟩
  let q := fun r => smoothAverage n u (r/2)
  have hq : tsupport q ⊆ Icc (-1) (2*b+1) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have h := smoothAverage_support n hs
      (subset_tsupport (smoothAverage n u) (show x/2 ∈ support (smoothAverage n u) from hx))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hq' : tsupport q ⊆ Ioo (-2) (2*b+2) :=
    hq.trans (Icc_subset_Ioo (by norm_num) (by linarith))
  refine ⟨q, (smoothAverage_contDiff n hu).comp (by fun_prop),
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport q).trans hq), hq', ?_⟩
  have hI : Integrable (smoothAverage n u) :=
    (smoothingBump n).integrable_normed.integrable_convolution _ hu
  have hS : support (smoothAverage n u) ⊆ Icc (-1) (b+1) :=
    (subset_tsupport _).trans ((smoothAverage_support n hs).trans
      (Icc_subset_Icc (by norm_num) (by linarith)))
  filter_upwards [hw' n, hv] with p hp hp'
  have hAff := areaEnclosureCompactFourier_affine (a := -1) (b := b+1) (by linarith)
    (r := 2) (by norm_num) 0 (fun t => (smoothAverage n u t : ℂ)) (p.val : ℂ)
  simp only [mul_neg, mul_one, add_zero, sub_zero, mul_add, Complex.ofReal_ofNat, enclosurePhase,
    Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, smul_eq_mul] at hAff
  rw [hp, hp', hAff, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul,
    chiralCompactFourier_eq_transform1 hI hS, smoothAverage_transform n hu]
  have hp0 : 0 < p.val := p.property
  have hScale : radialScale c p.val = 2 * Real.sqrt (2*p.val/c.hbar) := by
    apply (sq_eq_sq₀ (by unfold radialScale; positivity [c.quantum])
      (by positivity)).mp
    rw [radialScale_sq c p.property, mul_pow, Real.sq_sqrt (by positivity [c.quantum])]
    ring
  unfold radialScale at hScale
  simp only [hScale, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end QG.Scalar.Measurements.Area.Cone
