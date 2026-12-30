import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal

noncomputable section

namespace QG.Scalar.Fields

open QG.Scalar.Measurements.Stations Set Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

private def timeKernel (l : ℝ) (ψ : ℝ → ℝ) (n : ℤ) (W : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (W p : ℂ) * (ψ p.1 : ℂ) * fourier n (p.1 : AddCircle l)

private theorem timeKernel_continuousOn {b l : ℝ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (n : ℤ) {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 l ×ˢ Ioo 0 b)) :
    ContinuousOn (timeKernel l ψ n W) (Icc 0 l ×ˢ Ioo 0 b) := by
  have hFourier : Continuous (fun t : ℝ => fourier n (t : AddCircle l)) :=
    (map_continuous (fourier n)).comp (AddCircle.continuous_mk' l)
  exact ((Complex.continuous_ofReal.comp_continuousOn hW).mul
    (Complex.continuous_ofReal.comp (hψ.comp continuous_fst)).continuousOn).mul
      (hFourier.comp continuous_fst).continuousOn

private theorem timeSignal_fubini {b l : ℝ} (hl : 0 < l) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (n : ℤ) {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W (Icc 0 l ×ˢ Ioo 0 b))
    {f : ℝ → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ Ioo 0 b) :
    let R := fun r => (∫ t in (0:ℝ)..l, timeKernel l ψ n W (t,r)) * f r
    IntegrableOn R (tsupport f) ∧
      stationWaveSignal l (fun p => ψ p.1) W n f =
        (((Real.sqrt l)⁻¹ : ℝ) : ℂ) * ∫ r in tsupport f, R r := by
  intro R
  let K := tsupport f
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hs.trans Ioo_subset_Icc_self)
  let P (p : ℝ × ℝ) := timeKernel l ψ n W p * f p.2
  have hP : Integrable P ((volume.restrict (uIoc (0:ℝ) l)).prod (volume.restrict K)) := by
    have hCont : ContinuousOn P (Icc 0 l ×ˢ K) :=
      ((timeKernel_continuousOn hψ n hW).mono (prod_mono Subset.rfl hs)).mul
        (hf.comp continuous_snd).continuousOn
    rw [uIoc_of_le hl.le, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hCont.integrableOn_compact (isCompact_Icc.prod hK)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  constructor
  · change Integrable R ((volume : Measure ℝ).restrict K)
    convert hP.integral_prod_right using 1
    funext r
    simp only [R, P, integral_mul_const, intervalIntegral.integral_of_le hl.le,
      uIoc_of_le hl.le]
  let scale : ℂ := (((Real.sqrt l)⁻¹ : ℝ) : ℂ)
  let load (t r : ℝ) : ℂ :=
    (stationWaveLoad (fun p => ψ p.1) W (t,r) : ℂ) *
      ((Real.sqrt l)⁻¹ • (fourier n (t : AddCircle l) • f r))
  change (∫ t in (0:ℝ)..l, ∫ r, load t r) = scale * ∫ r in K, R r
  calc
    _ = ∫ t in (0:ℝ)..l, ∫ r in K, scale * P (t,r) := by
      apply intervalIntegral.integral_congr
      intro t _
      have hRestrict : (∫ r in K, load t r) = ∫ r, load t r :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
          simp only [load, image_eq_zero_of_notMem_tsupport hr, smul_zero, mul_zero]
      change (∫ r, load t r) = ∫ r in K, scale * P (t,r)
      rw [← hRestrict]
      apply setIntegral_congr_fun hK.measurableSet
      intro r hr
      simp only [load, stationWaveLoad, ite_eq_left (hs hr).1, Complex.ofReal_mul,
        Complex.real_smul, smul_eq_mul, P, timeKernel, scale]
      ring
    _ = scale * (∫ t in (0:ℝ)..l, ∫ r in K, P (t,r)) := by
      simp_rw [integral_const_mul, intervalIntegral.integral_const_mul]
    _ = scale * (∫ r in K, ∫ t in (0:ℝ)..l, P (t,r)) := by
      exact congrArg (scale * ·) (intervalIntegral_integral_swap (f := fun t r => P (t,r)) hP)
    _ = _ := by simp only [P, intervalIntegral.integral_mul_const, R]

private theorem radial_norm_bound {b : ℝ} (hb : 0 < b) {f : ℝ → ℂ} (hf : Continuous f)
    (hs : tsupport f ⊆ Ioo 0 b) :
    (∫ r in tsupport f, ‖f r‖) ≤ Real.sqrt b * Real.sqrt (∫ r : ℝ, ‖f r‖^2) := by
  have hK : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hs.trans Ioo_subset_Icc_self)
  let μ := (volume : Measure ℝ).restrict (Ioo 0 b)
  let : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hVol : μ.real univ = b := by
    rw [Measure.real, Measure.restrict_apply_univ]
    exact (Real.volume_real_Ioo_of_le hb.le).trans (sub_zero b)
  have hLp : MemLp (fun r => ‖f r‖) 2 μ :=
    (hf.memLp_of_hasCompactSupport hK).norm.mono_measure Measure.restrict_le_self
  have hL1 : (∫ r in tsupport f, ‖f r‖) = ∫ r, ‖f r‖ ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => ?_)).trans ?_
    · rw [image_eq_zero_of_notMem_tsupport hr, norm_zero]
    · symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), norm_zero]
  have hL2 : (∫ r, ‖f r‖^2 ∂μ) = ∫ r : ℝ, ‖f r‖^2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
      simp only [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ => 1) (g := fun r => ‖f r‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (memLp_const 1) (by simpa only [ENNReal.ofReal_ofNat] using hLp)
  rw [hL1]
  simpa only [one_mul, one_pow, Real.rpow_two, ← Real.sqrt_eq_rpow, integral_const,
    smul_eq_mul, mul_one, hVol, hL2] using hCS

theorem flight_frame_time_signal {b l M : ℝ} (hl : 0 < l) (hb : 0 < b) (hM : 0 ≤ M)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {W U : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (Icc 0 l ×ˢ Ioo 0 b))
    (hU : ContinuousOn U (Icc 0 l ×ˢ Ioo 0 b))
    (n : ℤ) (h : ∀ r ∈ Ioo 0 b, ‖∫ t in (0:ℝ)..l,
      ((W (t,r) : ℂ) + Complex.I * (U (t,r) : ℂ)) *
        (ψ t : ℂ) * (fourier n (t : AddCircle l) : ℂ)‖ ≤ M)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo 0 b) :
    |(stationWaveSignal l (fun p => ψ p.1) W n f).re -
      (stationWaveSignal l (fun p => ψ p.1) U n f).im| ≤
      (Real.sqrt l)⁻¹ * Real.sqrt b * M * Real.sqrt (∫ r : ℝ, ‖f r‖^2) := by
  let K := tsupport f
  let J (r : ℝ) := ∫ t in (0:ℝ)..l,
    ((W (t,r) : ℂ) + Complex.I * (U (t,r) : ℂ)) * (ψ t : ℂ) * fourier n (t : AddCircle l)
  let R (V : ℝ × ℝ → ℝ) (r : ℝ) := (∫ t in (0:ℝ)..l, timeKernel l ψ n V (t,r)) * f r
  let scale : ℝ := (Real.sqrt l)⁻¹
  have hScale : 0 ≤ scale := inv_nonneg.mpr (Real.sqrt_nonneg l)
  have hKMeas : MeasurableSet K := (isClosed_tsupport f).measurableSet
  obtain ⟨hWInt, hWEq⟩ := timeSignal_fubini hl hψ n hW hf.continuous hs
  obtain ⟨hUInt, hUEq⟩ := timeSignal_fubini hl hψ n hU hf.continuous hs
  have hWInt : IntegrableOn (R W) K := hWInt
  have hUInt : IntegrableOn (R U) K := hUInt
  have hPoint (r : ℝ) (hr : r ∈ K) : R W r + Complex.I * R U r = J r * f r := by
    have hTime (V : ℝ × ℝ → ℝ) (hV : ContinuousOn V (Icc 0 l ×ˢ Ioo 0 b)) :
        IntervalIntegrable (fun t => timeKernel l ψ n V (t,r)) volume 0 l := by
      refine ((timeKernel_continuousOn hψ n hV).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, hs hr⟩)
        ).intervalIntegrable_of_Icc hl.le
    have hLinear : (∫ t in (0:ℝ)..l, timeKernel l ψ n W (t,r)) +
        Complex.I * (∫ t in (0:ℝ)..l, timeKernel l ψ n U (t,r)) = J r := by
      rw [← intervalIntegral.integral_const_mul Complex.I,
        ← intervalIntegral.integral_add (hTime W hW) ((hTime U hU).const_mul Complex.I)]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [timeKernel]
      ring
    dsimp only [R]
    rw [← hLinear]
    ring
  have hJInt : IntegrableOn (fun r => J r * f r) K :=
    (hWInt.add (hUInt.const_mul Complex.I)).congr ((ae_restrict_mem hKMeas).mono hPoint)
  have hPair : stationWaveSignal l (fun p => ψ p.1) W n f +
      Complex.I * stationWaveSignal l (fun p => ψ p.1) U n f =
      (scale : ℂ) * ∫ r in K, J r * f r := by
    rw [hWEq, hUEq]
    change (scale : ℂ) * (∫ r in K, R W r) + Complex.I * ((scale : ℂ) * ∫ r in K, R U r) = _
    calc
      _ = (scale : ℂ) * ((∫ r in K, R W r) + Complex.I * ∫ r in K, R U r) := by ring
      _ = _ := by
        rw [← integral_const_mul Complex.I, ← integral_add hWInt (hUInt.const_mul Complex.I),
          setIntegral_congr_fun hKMeas hPoint]
  have hfCompact : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport f) (hs.trans Ioo_subset_Icc_self)
  have hfInt : Integrable (fun r => ‖f r‖) volume :=
    (hf.continuous.integrable_of_hasCompactSupport hfCompact).norm
  have hRadial : ‖∫ r in K, J r * f r‖ ≤ M * ∫ r in K, ‖f r‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on hJInt.norm (hfInt.integrableOn.const_mul M) hKMeas fun r hr => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h r (hs hr)) (norm_nonneg _)
  calc
    _ = |(stationWaveSignal l (fun p => ψ p.1) W n f +
        Complex.I * stationWaveSignal l (fun p => ψ p.1) U n f).re| := by
      simp [Complex.mul_re, sub_eq_add_neg]
    _ ≤ ‖stationWaveSignal l (fun p => ψ p.1) W n f +
        Complex.I * stationWaveSignal l (fun p => ψ p.1) U n f‖ :=
      Complex.abs_re_le_norm _
    _ = scale * ‖∫ r in K, J r * f r‖ := by
      rw [hPair, norm_mul, Complex.norm_real, Real.norm_of_nonneg hScale]
    _ ≤ scale * (M * (Real.sqrt b * Real.sqrt (∫ r : ℝ, ‖f r‖^2))) :=
      mul_le_mul_of_nonneg_left
        (hRadial.trans (mul_le_mul_of_nonneg_left (radial_norm_bound hb hf.continuous hs) hM)) hScale
    _ = _ := by dsimp only [scale]; ring

end QG.Scalar.Fields
