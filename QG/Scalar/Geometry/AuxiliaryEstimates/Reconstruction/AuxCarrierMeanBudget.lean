import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanDuhamel
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoffDerivative
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowRate

/-! The homogeneous entrance and signed pointwise budget for the real phase mean. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal InnerProductSpace Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private continuousOn_cylinderCutWaveSine_apply from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanDuhamel
open private carrierKirchhoffSphere_restrict_unitBall from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoffDerivative
open private cutPrice_finite from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource
open private cutRadialSymbol cylinderCutWaveCos_ae cylinderCutWaveCosRate
  cylinderCutWaveCosRate_ae cylinderCutWaveCos_hasDerivAt from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderFreeWave

private local instance carrierMeanBudgetProbability : IsProbabilityMeasure carrierKirchhoffSphere :=
  carrierKirchhoffSphere_probability

/-- The real physical phase mean of a projected configuration. -/
def carrierRealMean (n : ℕ) (u : ℝ → CylinderL2) (t : ℝ) (x : Space3) : ℝ :=
  (carrierCutMeanReadout n x (u t)).re

/-- The homogeneous part of the same physical mean, using the actual
cutoff cosine and sine operators. -/
def carrierMeanEntrance (Q : ℝ) (n : ℕ) (a v : CylinderL2) (t : ℝ) (x : Space3) : ℝ :=
  (carrierCutMeanReadout n x (cylinderCutWaveCos Q n t a + cylinderCutWaveSine Q n t v)).re

private theorem norm_carrierCutMeanReadout_le_of_majorant (n : ℕ) (x : Space3) (f : CylinderL2)
    {b : Space3 → ℝ} (hb : Integrable b volume) (hB : ∀ᵐ k ∂volume, 0 ≤ b k)
    (hf : ∀ᵐ k ∂volume, ‖f (0,k)‖ ≤ b k) :
    ‖carrierCutMeanReadout n x f‖ ≤ ‖(auxFourierNormalization : ℂ)‖ * ∫ k, b k := by
  rw [carrierCutMeanReadout_apply, carrierMeanReadout, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  have hi := integrable_cylinderCut_zeroMode n f
  have hphase : Continuous fun k : Space3 => cis ⟪k,x⟫_ℝ := by unfold cis; fun_prop
  have hm : Integrable (fun k => cis ⟪k,x⟫_ℝ * cylinderCut n f (0,k)) volume :=
    hi.mono (hphase.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (.of_forall fun k => by simp [cis, Complex.norm_exp_I_mul_ofReal])
  refine integral_mono_ae hm.norm hb ?_
  filter_upwards [cylinder_ae_section (cylinderCut_ae n f) 0, hB, hf] with k hc hk h
  simp only [norm_mul, cis, Complex.norm_exp_I_mul_ofReal, one_mul]
  classical
  by_cases hp : (0,k) ∈ cylinderCutSet n
  · simpa only [hc, indicator_of_mem hp] using h
  · simp [hc, indicator_of_notMem hp, hk]

private theorem fderiv_carrierCutMeanReadout_apply_axis (Q : ℝ) (n : ℕ) (f : CylinderL2)
    (x : Space3) (i : Axis) :
    fderiv ℝ (fun y => carrierCutMeanReadout n y f) x (axis i) =
      carrierCutMeanReadout n x (cylinderCutDerivative Q n i f) := by
  simp_rw [carrierCutMeanReadout_apply]
  have hm (l : ℤ) : Measurable (fun k => cylinderCut n f (l,k)) :=
    (Lp.stronglyMeasurable (cylinderCut n f)).measurable.comp (measurable_const.prodMk measurable_id)
  rw [fderiv_carrierMeanReadout_apply_axis _ x i hm (cutPrice_finite 1 n f).1,
    cylinderCut_cutDerivative]
  apply carrierMeanReadout_congr _ x
  filter_upwards [cylinder_ae_section (cylinderCutDerivative_ae Q n i f) 0,
    cylinder_ae_section (cylinderCut_ae n f) 0] with k hd hf
  classical
  have hQ : auxModeMultiplier Q i 0 k = auxModeMultiplier 0 i 0 k := by simp [auxModeMultiplier]
  by_cases hp : (0,k) ∈ cylinderCutSet n <;>
    simp [phaseModeDerivative, hd, hf, hp, hQ]

private theorem norm_carrierMeanEntrance_time_aux (Q : ℝ) (n : ℕ) (a v : CylinderL2)
    (t : ℝ) (x : Space3) {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume, ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ ≤ b k) :
    ‖carrierCutMeanReadout n x (cylinderCutWaveCosRate Q n t a + cylinderCutWaveCos Q n t v)‖ ≤
      ‖(auxFourierNormalization : ℂ)‖ * ∫ k, b k := by
  apply norm_carrierCutMeanReadout_le_of_majorant n x _ hb
  · exact hB.mono fun k hk => (by positivity : 0 ≤ ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖).trans hk
  · filter_upwards [cylinder_ae_section (Lp.coeFn_add (cylinderCutWaveCosRate Q n t a)
      (cylinderCutWaveCos Q n t v)) 0,
      cylinder_ae_section (cylinderCutWaveCosRate_ae Q n t a) 0,
      cylinder_ae_section (cylinderCutWaveCos_ae Q n t v) 0, hB] with k hadd ha hv hk
    rw [hadd, Pi.add_apply, ha, hv]
    classical
    by_cases hp : (0,k) ∈ cylinderCutSet n
    · simp only [cutRadialSymbol, hp, indicator_of_mem, shiftedFrequency,
        Int.cast_zero, mul_zero, zero_smul, add_zero, Complex.ofReal_neg, Complex.ofReal_mul]
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg k), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg k) (Real.abs_sin_le_one _))
          (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))).trans hk
    · simpa [cutRadialSymbol, hp] using
        (show 0 ≤ ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ from by positivity).trans hk

/-- The homogeneous time derivative costs one ordinary spatial moment
of the initial value and the undifferentiated initial mean velocity. -/
theorem abs_deriv_carrierMeanEntrance_time_le (Q : ℝ) (n : ℕ) (a v : CylinderL2)
    (t : ℝ) (x : Space3) {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume, ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ ≤ b k) :
    |deriv (fun s => carrierMeanEntrance Q n a v s x) t| ≤
      ‖(auxFourierNormalization : ℂ)‖ * ∫ k, b k := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
  let E := Complex.reCLM.comp ((carrierCutMeanReadout n x).restrictScalars ℝ)
  have hC := (R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveCos_hasDerivAt Q n t)).clm_apply
    (hasDerivAt_const t a)
  have hS := (R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveSine_hasDerivAt Q n t)).clm_apply
    (hasDerivAt_const t v)
  have h := E.hasFDerivAt.comp_hasDerivAt t (hC.add hS)
  have he : HasDerivAt (fun s => carrierMeanEntrance Q n a v s x)
      ((carrierCutMeanReadout n x
        (cylinderCutWaveCosRate Q n t a + cylinderCutWaveCos Q n t v)).re) t := by
    simpa only [R, E, carrierMeanEntrance, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_restrict_scalarsL', Function.comp_def, Pi.add_apply,
      Complex.reCLM_apply, map_zero, zero_add, add_zero] using h
  rw [he.deriv]
  exact (Complex.abs_re_le_norm _).trans (norm_carrierMeanEntrance_time_aux Q n a v t x hb hB)

/-- Every homogeneous spatial rate obeys the same ordinary mean
entrance envelope, uniformly in both carrier and cutoff. -/
theorem norm_fderiv_carrierMeanEntrance_complex_apply_axis_le (Q : ℝ) (n : ℕ)
    (a v : CylinderL2) (t : ℝ) (x : Space3) (i : Axis) {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume, ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ ≤ b k) :
    ‖fderiv ℝ (fun y => carrierCutMeanReadout n y
      (cylinderCutWaveCos Q n t a + cylinderCutWaveSine Q n t v)) x (axis i)‖ ≤
      ‖(auxFourierNormalization : ℂ)‖ * ∫ k, b k := by
  rw [fderiv_carrierCutMeanReadout_apply_axis Q]
  apply norm_carrierCutMeanReadout_le_of_majorant n x _ hb
  · exact hB.mono fun k hk => (by positivity : 0 ≤ ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖).trans hk
  · filter_upwards [cylinder_ae_section (cylinderCutDerivative_ae Q n i
      (cylinderCutWaveCos Q n t a + cylinderCutWaveSine Q n t v)) 0,
      cylinder_ae_section (Lp.coeFn_add (cylinderCutWaveCos Q n t a)
        (cylinderCutWaveSine Q n t v)) 0,
      cylinder_ae_section (cylinderCutWaveCos_ae Q n t a) 0,
      cylinder_ae_section (cylinderCutWaveSine_ae_cut Q n t v) 0,
      cylinder_ae_section (cylinderCut_ae n v) 0, hB] with k hd hadd ha hs hv hk
    rw [hd]
    classical
    by_cases hp : (0,k) ∈ cylinderCutSet n
    · rw [indicator_of_mem hp, hadd, Pi.add_apply, ha, hs, hv]
      have hdi : ‖auxModeMultiplier Q i 0 k‖ ≤ ‖k‖ := by
        simpa [shiftedFrequency] using norm_auxModeMultiplier_le Q i 0 k
      have hS := norm_cylinderSineMultiplier_mul_auxModeMultiplier_le Q t i (0,k)
      simp only [cutRadialSymbol, hp, indicator_of_mem, shiftedFrequency,
        Int.cast_zero, mul_zero, zero_smul, add_zero]
      rw [mul_add]
      apply (norm_add_le _ _).trans
      rw [← mul_assoc, ← mul_assoc, mul_comm (auxModeMultiplier Q i 0 k)
        (cylinderSineMultiplier Q t (0,k)), norm_mul, norm_mul (auxModeMultiplier Q i 0 k),
        Complex.norm_real, Real.norm_eq_abs,
        norm_mul (cylinderSineMultiplier Q t (0,k) * auxModeMultiplier Q i 0 k)]
      exact (add_le_add (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans hdi) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) hS)).trans hk
    · simpa [hp] using (show 0 ≤ ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ from by positivity).trans hk

private theorem contDiff_one_carrierCutMeanReadout (n : ℕ) (f : CylinderL2) :
    ContDiff ℝ 1 (fun y => carrierCutMeanReadout n y f) := by
  let g : ModeDensity := carrierMeanMode (fun l k => cylinderCut n f (l,k))
  have hm (l : ℤ) : Measurable (fun k => cylinderCut n f (l,k)) :=
    (Lp.stronglyMeasurable (cylinderCut n f)).measurable.comp (measurable_const.prodMk measurable_id)
  have hg := carrierMeanMode_measurable hm
  have h₀ : modeSourceNorm 0 1 g < ∞ := (modeSourceNorm_mean_le 0 1 hm).trans_lt (cutPrice_finite 0 n f).1
  have hi : Integrable (fun p : PhaseFrequency => g p.1 p.2) phaseFrequencyMeasure := by
    simpa only [weightedMode, auxModeWeight, pow_zero, Complex.ofReal_one, one_mul] using
      modeIntegrable_phaseFrequency hg h₀
  have hW : modeSourceNorm 1 1 g < ∞ := (modeSourceNorm_mean_le 1 1 hm).trans_lt (cutPrice_finite 1 n f).1
  have h : (fun y => carrierCutMeanReadout n y f) = evalMode 0 g 0 := by
    funext y
    rw [carrierCutMeanReadout_apply, evalMode_carrierMeanMode]
  rw [h]
  exact contDiff_one_evalMode 0 0 hg hi (phaseFrequency_firstMoment 0 hg hW)

private theorem hasDerivAt_axis_carrierRealMean_fixed (Q : ℝ) (n : ℕ) (f : CylinderL2)
    (x : Space3) (i : Axis) :
    HasDerivAt (fun b : ℝ => (carrierCutMeanReadout n (x + b • axis i) f).re)
      (carrierCutMeanReadout n x (cylinderCutDerivative Q n i f)).re 0 := by
  have hd := ((contDiff_one_carrierCutMeanReadout n f).differentiable (by norm_num) x).hasFDerivAt
  have hp : HasDerivAt (fun b : ℝ => x + b • axis i) (axis i) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
  have hd' : HasFDerivAt (Complex.reCLM ∘ fun y => carrierCutMeanReadout n y f)
      (Complex.reCLM.comp (fderiv ℝ (fun y => carrierCutMeanReadout n y f) x))
      (x + (0 : ℝ) • axis i) := by
    rw [zero_smul, add_zero]
    exact Complex.reCLM.hasFDerivAt.comp x hd
  have hc := hd'.comp_hasDerivAt (0 : ℝ) hp
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    fderiv_carrierCutMeanReadout_apply_axis Q] using hc

private theorem norm_carrierCutMeanReadout_le_uniform (n : ℕ) (x : Space3) (f : CylinderL2) :
    ‖carrierCutMeanReadout n x f‖ ≤
      (‖(auxFourierNormalization : ℂ)‖ * ‖cylinderCutToSource 0 n (Or.inl rfl)‖) * ‖f‖ := by
  let L := cylinderCutToSource 0 n (Or.inl rfl)
  rw [carrierCutMeanReadout_apply, ← carrierMeanReadout_congr (cylinderCutToSource_density
    0 n (Or.inl rfl) f 0) x]
  have h := carrierMeanReadout_enorm_le x (sourceDensity_measurable 0 (L f) 0).aestronglyMeasurable
  rw [modeSourceNorm_sourceDensity] at h
  have ha := ENNReal.toReal_mono (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top) h
  simp only [ENNReal.toReal_mul, toReal_enorm] at ha
  exact ha.trans ((mul_le_mul_of_nonneg_left (L.le_opNorm f) (norm_nonneg _)).trans_eq (by rw [mul_assoc]))

private theorem continuous_carrierCutMeanReadout_joint (n : ℕ) (F : ℝ → CylinderL2)
    (hF : Continuous F) :
    Continuous (fun p : ℝ × Space3 => carrierCutMeanReadout n p.2 (F p.1)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let C := ‖(auxFourierNormalization : ℂ)‖ * ‖cylinderCutToSource 0 n (Or.inl rfl)‖
  have h₁ : Tendsto (fun q : ℝ × Space3 => carrierCutMeanReadout n q.2 (F q.1 - F p.1))
      (𝓝 p) (𝓝 0) := by
    refine squeeze_zero_norm (fun q => norm_carrierCutMeanReadout_le_uniform n q.2 _) ?_
    have hC : Continuous (fun q : ℝ × Space3 => C * ‖F q.1 - F p.1‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using (hC.continuousAt (x := p)).tendsto
  have h₂ : ContinuousAt (fun q : ℝ × Space3 => carrierCutMeanReadout n q.2 (F p.1)) p :=
    ((contDiff_one_carrierCutMeanReadout n (F p.1)).continuous.comp continuous_snd).continuousAt
  change Tendsto _ _ _
  simpa only [Pi.add_apply, map_sub, sub_add_cancel, zero_add] using h₁.add h₂.tendsto

/-- The real projected source gradient obtained with ordinary, unshifted
spatial Fourier derivatives on the phase mean. -/
def carrierCutRealMeanGradient (n : ℕ) (F : ℝ → CylinderL2) (p : ℝ × Space3) :
    Space3 →L[ℝ] ℝ :=
  ∑ i : Axis, (carrierRealMean n (fun s => cylinderCutDerivative 0 n i (F s)) p.1 p.2) •
    EuclideanSpace.proj i

theorem continuous_carrierCutRealMeanGradient (n : ℕ) (F : ℝ → CylinderL2)
    (hF : Continuous F) : Continuous (carrierCutRealMeanGradient n F) := by
  unfold carrierCutRealMeanGradient
  apply continuous_finsetSum _ fun i _ => ?_
  exact (Complex.continuous_re.comp (continuous_carrierCutMeanReadout_joint n _
    ((cylinderCutDerivative 0 n i).continuous.comp hF))).smul continuous_const

theorem hasFDerivAt_carrierRealMean_space (n : ℕ) (F : ℝ → CylinderL2) (s : ℝ) (x : Space3) :
    HasFDerivAt (carrierRealMean n F s) (carrierCutRealMeanGradient n F (s,x)) x := by
  have hd := ((contDiff_one_carrierCutMeanReadout n (F s)).differentiable (by norm_num) x).hasFDerivAt
  refine (Complex.reCLM.hasFDerivAt.comp x hd).congr_fderiv ?_
  ext y
  have hAxis (i : Axis) : (Complex.reCLM.comp
      (fderiv ℝ (fun y => carrierCutMeanReadout n y (F s)) x)) (axis i) =
      carrierCutRealMeanGradient n F (s,x) (axis i) := by
    rw [ContinuousLinearMap.comp_apply, fderiv_carrierCutMeanReadout_apply_axis 0]
    simp [carrierCutRealMeanGradient, carrierRealMean, axis, EuclideanSpace.proj, PiLp.single_apply]
  rw [← QG.Geometry.axis_sum y]
  simp only [map_sum, map_smul, hAxis]

set_option maxHeartbeats 800000 in
theorem carrierRealMean_eq_duhamel (Q : ℝ) (n : ℕ) (t : ℝ) (x : Space3)
    (u v F : ℝ → CylinderL2) (hproj : cylinderCut n (u t) = u t)
    (hu : ∀ s ∈ uIcc 0 t, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ uIcc 0 t, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F) :
    carrierRealMean n u t x = carrierMeanEntrance Q n (u 0) (v 0) t x +
      ∫ s in 0..t, ∫ ω, (t-s) * carrierRealMean n F s (x + (t-s) • ω) ∂carrierKirchhoffSphere := by
  have he := congrArg Complex.re (carrierCutMeanReadout_value_eq_duhamel Q n t x u v F
    hproj hu hv hF.continuousOn)
  simp only [Complex.add_re] at he
  rw [carrierRealMean, carrierMeanEntrance, map_add, he, Complex.add_re]
  congr 1
  let K (p : ℝ × Space3) := (↑(t-p.1) : ℂ) * carrierCutMeanReadout n (x + (t-p.1) • p.2) (F p.1)
  have hi (s : ℝ) : Integrable (fun ω => K (s,ω)) carrierKirchhoffSphere := by
    rw [← carrierKirchhoffSphere_restrict_unitBall]
    have hArg : Continuous (fun ω : Space3 => x + (t-s) • ω) := by fun_prop
    have hC : Continuous (fun ω : Space3 =>
        (↑(t-s) : ℂ) * carrierCutMeanReadout n (x + (t-s) • ω) (F s)) :=
      continuous_const.mul ((contDiff_one_carrierCutMeanReadout n (F s)).continuous.comp hArg)
    exact hC.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hI : IntervalIntegrable (fun s => ∫ ω, K (s,ω) ∂carrierKirchhoffSphere) volume 0 t := by
    have h : (fun s => ∫ ω, K (s,ω) ∂carrierKirchhoffSphere) =
        fun s => carrierCutMeanReadout n x (cylinderCutWaveSine Q n (t-s) (F s)) := by
      funext s
      rw [carrierCutMeanReadout_waveSine]
      change (∫ ω, (↑(t-s) : ℂ) * carrierCutMeanReadout n (x + (t-s) • ω) (F s)
        ∂carrierKirchhoffSphere) = _
      exact integral_const_mul _ _
    rw [h]
    exact ((carrierCutMeanReadout n x).continuous.comp_continuousOn
      (continuousOn_cylinderCutWaveSine_apply Q n t F hF.continuousOn)).intervalIntegrable
  have hre :
      (carrierMeanKirchhoffDuhamel t x (fun s y => carrierCutMeanReadout n y (F s))).re =
        Complex.reCLM (∫ s in 0..t, ∫ ω, K (s,ω) ∂carrierKirchhoffSphere) := by
    simp only [carrierMeanKirchhoffDuhamel, K, integral_const_mul, Complex.reCLM_apply]
  rw [hre, ← Complex.reCLM.intervalIntegral_comp_comm hI]
  apply intervalIntegral.integral_congr
  intro s _
  change Complex.reCLM (∫ ω, K (s,ω) ∂carrierKirchhoffSphere) = _
  rw [← Complex.reCLM.integral_comp_comm (hi s)]
  apply integral_congr_ae
  exact .of_forall fun ω => by simp [K, carrierRealMean, Complex.mul_re]

/-- The slow entrance bounds give the same quadratic majorant for both
time and ordinary spatial derivatives of the homogeneous mean. -/
theorem exists_carrierMeanEntrance_quadratic_majorant (Q : ℝ) (a v : CylinderL2)
    (A V : ModeDensity)
    (ha : ⇑a =ᵐ[phaseFrequencyMeasure] fun p => A p.1 p.2)
    (hv : ⇑v =ᵐ[phaseFrequencyMeasure] fun p => V p.1 p.2)
    {μ : ℝ} {C₀ C₁ : ℝ≥0∞} (hC₀ : C₀ < ∞) (hC₁ : C₁ < ∞)
    (hA₁ : modeSourceNorm 45 1 A ≤ C₀ * ENNReal.ofReal (μ ^ 2))
    (hV₁ : CarrierSlowBound Q 1 V (C₁ * ENNReal.ofReal (μ ^ 2))) :
    ∃ b : Space3 → ℝ, Integrable b volume ∧
      (∀ᵐ k ∂volume, ‖k‖ * ‖a (0,k)‖ + ‖v (0,k)‖ ≤ b k) ∧
      ‖(auxFourierNormalization : ℂ)‖ * (∫ k, b k) ≤
        (‖(auxFourierNormalization : ℂ)‖ * (C₀.toReal + C₁.toReal)) * μ ^ 2 := by
  let a₁ := weightedMode 1 A 0
  let v₀ := weightedMode 0 (carrierMeanMode V) 0
  have ha₁ : eLpNorm a₁ 1 volume ≤ C₀ * ENNReal.ofReal (μ ^ 2) :=
    (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 1 A l) 1 volume) 0).trans
      ((modeSourceNorm_order_mono (by norm_num : 1 ≤ 45) 1 A).trans hA₁)
  have hv₀ : eLpNorm v₀ 1 volume ≤ C₁ * ENNReal.ofReal (μ ^ 2) :=
    (ENNReal.le_tsum (f := fun l => eLpNorm (weightedMode 0 (carrierMeanMode V) l) 1 volume) 0).trans
      ((modeSourceNorm_order_mono (by norm_num : 0 ≤ 44) 1 _).trans (carrierSlowBound_iff.mp hV₁).2)
  have hAt : C₀ * ENNReal.ofReal (μ ^ 2) < ∞ := ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top
  have hVt : C₁ * ENNReal.ofReal (μ ^ 2) < ∞ := ENNReal.mul_lt_top hC₁ ENNReal.ofReal_lt_top
  have hAi : Integrable a₁ volume := memLp_one_iff_integrable.mp (ha₁.trans_lt hAt)
  have hVi : Integrable v₀ volume := memLp_one_iff_integrable.mp (hv₀.trans_lt hVt)
  refine ⟨fun k => ‖a₁ k‖ + ‖v₀ k‖, hAi.norm.add hVi.norm, ?_, ?_⟩
  · filter_upwards [cylinder_ae_section ha 0, cylinder_ae_section hv 0] with k hak hvk
    have ha' : ‖a₁ k‖ = bracket k * ‖A 0 k‖ := by
      simp [a₁, norm_weightedMode, auxModeWeight]
    have hv' : ‖v₀ k‖ = ‖V 0 k‖ := by simp [v₀, norm_weightedMode, auxModeWeight, carrierMeanMode]
    have hk : ‖k‖ ≤ bracket k := by
      unfold bracket
      exact Real.le_sqrt_of_sq_le (by linarith)
    rw [hak, hvk, ha', hv']
    exact add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) le_rfl
  · have h (f : Space3 → ℂ) (hf : Integrable f volume) :
        (∫ k, ‖f k‖) = (eLpNorm f 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
        integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
    rw [integral_add hAi.norm hVi.norm, h a₁ hAi, h v₀ hVi, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg μ), add_mul] using
      add_le_add (ENNReal.toReal_mono hAt.ne ha₁) (ENNReal.toReal_mono hVt.ne hv₀)

/-- At every point of either signed time slab, the mean time rate and
each ordinary mean spatial rate are bounded by the same entrance and
forcing envelopes. -/
theorem carrierRealMean_signed_rates_le (Q : ℝ) (n : ℕ) {t T : ℝ} (ht : |t| < T)
    (x : Space3) (u v F : ℝ → CylinderL2)
    (hproj : ∀ s ∈ Ioo (-T) T, cylinderCut n (u s) = u s)
    (hu : ∀ s ∈ Ioo (-T) T, HasDerivAt u (v s) s)
    (hv : ∀ s ∈ Ioo (-T) T, HasDerivAt v (-cylinderCutWaveFrequencySq Q n (u s) + F s) s)
    (hF : Continuous F)
    {b : Space3 → ℝ} (hb : Integrable b volume)
    (hB : ∀ᵐ k ∂volume, ‖k‖ * ‖(u 0) (0,k)‖ + ‖(v 0) (0,k)‖ ≤ b k)
    (M N : ℝ → ℝ) (hM : ContinuousOn M (uIcc 0 t)) (hN : ContinuousOn N (uIcc 0 t))
    (hFM : ∀ s ∈ uIcc 0 t, ∀ y, |carrierRealMean n F s y| ≤ M s)
    (hDN : ∀ s ∈ uIcc 0 t, ∀ y, ‖carrierCutRealMeanGradient n F (s,y)‖ ≤ N s) :
    let E := ‖(auxFourierNormalization : ℂ)‖ * ∫ k, b k
    let S := ∫ s in Ι 0 t, (M s + T * N s)
    |carrierRealMean n v t x| ≤ E + S ∧
      ∀ i : Axis, |(carrierCutRealMeanGradient n u (t,x)) (axis i)| ≤ E + S := by
  let P := Ioo (-T) T
  have ht' : t ∈ P := abs_lt.mp ht
  have hT : 0 < T := (abs_nonneg t).trans_lt ht
  have hin (r : ℝ) (hr : r ∈ P) : uIcc 0 r ⊆ P := ordConnected_Ioo.uIcc_subset
    ⟨neg_lt_zero.mpr hT, hT⟩ hr
  have hEq (r : ℝ) (hr : r ∈ P) (y : Space3) := carrierRealMean_eq_duhamel Q n r y u v F
    (hproj r hr) (fun s hs => hu s (hin r hr hs)) (fun s hs => hv s (hin r hr hs)) hF
  let F₀ (p : ℝ × Space3) := carrierRealMean n F p.1 p.2
  let D := carrierCutRealMeanGradient n F
  have hF₀ : Continuous F₀ :=
    Complex.continuous_re.comp (continuous_carrierCutMeanReadout_joint n F hF)
  have hD : Continuous D := continuous_carrierCutRealMeanGradient n F hF
  have hFD (s : ℝ) (y : Space3) : HasFDerivAt (fun z => F₀ (s,z)) (D (s,y)) y :=
    hasFDerivAt_carrierRealMean_space n F s y
  have hTime := abs_deriv_carrierKirchhoff_time_le ht.le x F₀ D hF₀ hD hFD M N hM hN hFM hDN
  have hhomTime := abs_deriv_carrierMeanEntrance_time_le Q n (u 0) (v 0) t x hb hB
  have hhomDt : DifferentiableAt ℝ (fun r => carrierMeanEntrance Q n (u 0) (v 0) r x) t := by
    let R := ContinuousLinearMap.restrictScalarsL ℂ (E := CylinderL2) (F := CylinderL2) ℝ ℝ
    have hc := R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveCos_hasDerivAt Q n t)
    have hs := R.hasFDerivAt.comp_hasDerivAt t (cylinderCutWaveSine_hasDerivAt Q n t)
    exact Complex.reCLM.differentiableAt.comp t
      (((carrierCutMeanReadout n x).restrictScalars ℝ).differentiableAt.comp t
      (((hc.clm_apply (hasDerivAt_const t (u 0))).add (hs.clm_apply (hasDerivAt_const t (v 0)))).differentiableAt))
  have hsrcDt := (hasDerivAt_carrierKirchhoff_time t x F₀ D hF₀ hD hFD M N hM hN hFM hDN).differentiableAt
  have hEvalDt : HasDerivAt (fun s => carrierRealMean n u s x) (carrierRealMean n v t x) t :=
    (Complex.reCLM.comp ((carrierCutMeanReadout n x).restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t (hu t ht')
  have hTimeEq : (fun s => carrierRealMean n u s x) =ᶠ[𝓝 t]
      (fun s => carrierMeanEntrance Q n (u 0) (v 0) s x +
        ∫ r in 0..s, ∫ ω, (s-r) * F₀ (r, x + (s-r) • ω) ∂carrierKirchhoffSphere) := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with r hr using hEq r hr x
  constructor
  · rw [← hEvalDt.deriv, hTimeEq.deriv_eq, deriv_fun_add hhomDt hsrcDt]
    exact (abs_add_le _ _).trans (add_le_add hhomTime hTime)
  · intro i
    let a := cylinderCutWaveCos Q n t (u 0) + cylinderCutWaveSine Q n t (v 0)
    have he : ‖axis i‖ ≤ 1 := by simp [axis]
    have hhomS := hasDerivAt_axis_carrierRealMean_fixed Q n a x i
    have hhS := (Complex.abs_re_le_norm
      (carrierCutMeanReadout n x (cylinderCutDerivative Q n i a))).trans
      (by simpa only [a, fderiv_carrierCutMeanReadout_apply_axis Q] using
        norm_fderiv_carrierMeanEntrance_complex_apply_axis_le Q n (u 0) (v 0) t x i hb hB)
    have hsrcS := hasDerivAt_carrierKirchhoff_space t x (axis i) F₀ D hF₀ hD hFD N hN hDN
    have hspaceEq (r : ℝ) :
        carrierRealMean n u t (x + r • axis i) =
          (carrierCutMeanReadout n (x + r • axis i) a).re +
            ∫ s in 0..t, ∫ ω, (t-s) * F₀ (s, x + r • axis i + (t-s) • ω) ∂carrierKirchhoffSphere :=
      hEq t ht' _
    have hs := (hhomS.add hsrcS).congr_of_eventuallyEq (.of_forall hspaceEq)
    have hfd := hasFDerivAt_carrierRealMean_space n u t x
    have hp : HasDerivAt (fun r : ℝ => x + r • axis i) (axis i) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
    have hD' : HasFDerivAt (carrierRealMean n u t) (carrierCutRealMeanGradient n u (t,x))
        (x + (0 : ℝ) • axis i) := by simpa using hfd
    have hEvalDs : HasDerivAt (fun r : ℝ => carrierRealMean n u t (x + r • axis i))
        (carrierCutRealMeanGradient n u (t,x) (axis i)) 0 := by
      simpa only [Function.comp_def] using hD'.comp_hasDerivAt (0 : ℝ) hp
    rw [hEvalDs.deriv.symm.trans hs.deriv]
    have hsrcSb := carrierKirchhoff_space_bound ht.le x (axis i) he D hD N hN hDN
    have hMpos : ∀ s ∈ Ι 0 t, 0 ≤ M s := fun s hs => (abs_nonneg _).trans (hFM s (uIoc_subset_uIcc hs) x)
    have hI₁ := intervalIntegrable_iff.mp (hM.intervalIntegrable (μ := volume))
    have hI₂ := intervalIntegrable_iff.mp ((hN.const_mul T).intervalIntegrable (μ := volume))
    have hmono : T * (∫ s in Ι 0 t, N s) ≤ ∫ s in Ι 0 t, (M s + T * N s) := by
      rw [integral_add hI₁ hI₂, integral_const_mul]
      exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_uIoc hMpos)
    exact (abs_add_le _ _).trans (add_le_add hhS (hsrcSb.trans hmono))

end QG.Scalar.Geometry.AuxiliaryPrice
