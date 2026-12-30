import QG.Scalar.BlackHoles.Evaporation.Observations.CalorimeterMode
import QG.Scalar.Scattering.Delay.DelayFourierLp

/-! The whole-time energy of the literal phase-axis reading. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ComplexOrder ENNReal FourierTransform InnerProductSpace NNReal

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson

local instance oldAxisSolidFinite : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private theorem oldLp_integral_sq {X F : Type*} [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {f : X → F} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ := integral_complex_ofReal.symm
    _ = ⟪hf.toLp f, hf.toLp f⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    _ = _ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

private theorem old_axis_angular_bound {a f : Angle → RealFrameFibre}
    (ha : MemLp a 2 solid) (hf : MemLp f 2 solid) (ha₁ : (∫ n, ‖a n‖ ^ 2 ∂solid) = 1) :
    ‖∫ n, ⟪a n, f n⟫_ℂ ∂solid‖ ^ 2 ≤ ∫ n, ‖f n‖ ^ 2 ∂solid := by
  have h : (∫ n, ⟪a n, f n⟫_ℂ ∂solid) = ⟪ha.toLp a, hf.toLp f⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hf.coeFn_toLp] with n hn₁ hn₂
    rw [hn₁, hn₂]
  have hn : ‖ha.toLp a‖ = 1 := by
    have hn := (oldLp_integral_sq ha).symm.trans ha₁
    nlinarith [norm_nonneg (ha.toLp a)]
  rw [h, oldLp_integral_sq hf]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [hn, one_mul] using
    (norm_inner_le_norm (ha.toLp a) (hf.toLp f))) 2

private theorem oldAxis_integrand_bound (H : Harmonics) (i : ModeIndex)
    {f : Amp} (hf : Amplitude f) {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0)
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ h ∈ I, h ≤ M) :
    let W : Wave := I.indicator fun h => (Real.sqrt h : ℂ) * h *
      (∫ n : Angle, ∑ a, angularFiber H i n.val a * f (h • n.val) a ∂solid)
    MemLp W 2 volume ∧ (∫ h, ‖W h‖ ^ 2) ≤ M * normAmp f ^ 2 := by
  let W : Wave := I.indicator fun h => (Real.sqrt h : ℂ) * h *
    (∫ n : Angle, ∑ a, angularFiber H i n.val a * f (h • n.val) a ∂solid)
  let C : Set Space3 := {0}ᶜ
  let T := homeomorphUnitSphereProd Space3
  let σ : Measure (Ioi (0 : ℝ)) := volume.comap Subtype.val
  let ν := Measure.volumeIoiPow 2
  let X (p : Angle × Ioi (0 : ℝ)) := packFrame f (p.2.val • p.1.val)
  let A (n : Angle) : RealFrameFibre :=
    WithLp.toLp 2 fun a => (angularFiber H i n.val a : ℂ)
  let E (r : Ioi (0 : ℝ)) := ∫ n : Angle, ‖X (n, r)‖ ^ 2 ∂solid
  let B (r : Ioi (0 : ℝ)) := ∫ n : Angle, ⟪A n, X (n, r)⟫_ℂ ∂solid
  let Z (r : Ioi (0 : ℝ)) := r.val ^ 2 * E r
  have hC : MeasurableSet C := (measurableSet_singleton _).compl
  have hI' := hI.isClosed.measurableSet
  have hdim : Module.finrank ℝ Space3 - 1 = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2
    rw [finrank_euclideanSpace_fin]
  have hT : MeasurePreserving T (volume.comap ((↑) : C → Space3)) (solid.prod ν) := by
    rw [show ν = Measure.volumeIoiPow 2 from rfl, ← hdim]
    exact (volume : Measure Space3).measurePreserving_homeomorphUnitSphereProd
  have hChart (k : C) : packFrame f k.val = X (T k) := by
    have h := homeomorphUnitSphereProd_symm_apply_coe Space3 (T k)
    rw [T.symm_apply_apply] at h
    exact congrArg (packFrame f) h
  have hF := packFrame_memLp f hf
  have hX : MemLp X 2 (solid.prod ν) := by
    rw [← hT.map_eq, (Homeomorph.measurableEmbedding T).memLp_map_measure_iff]
    have hSub : MemLp (packFrame f ∘ ((↑) : C → Space3)) 2
        (volume.comap ((↑) : C → Space3)) := by
      rw [← (MeasurableEmbedding.subtype_coe hC).memLp_map_measure_iff, map_comap_subtype_coe hC]
      exact hF.restrict _
    convert hSub using 1
    exact funext fun k => (hChart k).symm
  have hXsq : Integrable (fun p => ‖X p‖ ^ 2) (solid.prod ν) := hX.integrable_norm_pow (by decide)
  have hE : Integrable E ν := hXsq.integral_prod_right
  have hEscalar : (∫ r, E r ∂ν) = normAmp f ^ 2 := by
    rw [← integral_prod_symm _ hXsq, ← hT.integral_comp (Homeomorph.measurableEmbedding _) _]
    calc
      _ = ∫ k : C, ‖packFrame f k.val‖ ^ 2 ∂(volume.comap ((↑) : C → Space3)) := by
        apply integral_congr_ae
        exact .of_forall fun k => congrArg (fun z : RealFrameFibre => ‖z‖ ^ 2) (hChart k).symm
      _ = ∫ k, ‖packFrame f k‖ ^ 2 := by
        rw [integral_subtype_comap hC (fun k => ‖packFrame f k‖ ^ 2), restrict_compl_singleton]
      _ = _ := by
        rw [oldLp_integral_sq hF, ← ampLp_norm hf]
        simp only [ampLp, dite_eq_left hf]
  have hMeasR : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.val ^ 2)) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  have hν : ν = σ.withDensity (fun r => (Real.toNNReal (r.val ^ 2) : ℝ≥0∞)) := by
    simp only [ν, σ, Measure.volumeIoiPow, ENNReal.ofReal]
  have hAc : σ ≪ ν := by
    rw [hν]
    apply withDensity_absolutelyContinuous' hMeasR.coe_nnreal_ennreal.aemeasurable
    exact .of_forall fun r => by
      have hr : 0 < r.val := r.property
      exact ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (sq_pos_of_pos hr)).ne'
  have hZ : Integrable Z σ := by
    rw [hν, integrable_withDensity_iff_integrable_smul hMeasR] at hE
    simpa only [Z, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul] using hE
  have hZnorm : (∫ r, Z r ∂σ) = normAmp f ^ 2 := by
    rw [← hEscalar, hν, integral_withDensity_eq_integral_smul hMeasR]
    simp only [Z, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  have hAcont : Continuous A := by
    apply (PiLp.continuous_toLp 2 (fun _ : Component => ℂ)).comp
    apply continuous_pi
    intro a
    apply Complex.continuous_ofReal.comp
    apply (angularFiber_continuousOn H i a).comp_continuous continuous_subtype_val
    intro n
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hA : MemLp A 2 solid := hAcont.memLp_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))
  have hA₁ : (∫ n, ‖A n‖ ^ 2 ∂solid) = 1 := by
    calc
      _ = ∫ n : Angle, ∑ a, angularFiber H i n.val a * angularFiber H i n.val a ∂solid := by
        apply integral_congr_ae
        refine .of_forall fun n => ?_
        simp only [EuclideanSpace.norm_sq_eq, A, Complex.norm_real]
        apply Finset.sum_congr rfl
        intro a _
        rw [Real.norm_eq_abs, sq_abs, pow_two]
      _ = _ := by simpa using angularFiber_inner H i i
  have hB : AEStronglyMeasurable B ν := by
    have hm : AEStronglyMeasurable (fun p : Angle × Ioi (0 : ℝ) => ⟪A p.1, X p⟫_ℂ)
        (solid.prod ν) := hA.aestronglyMeasurable.comp_fst.inner hX.aestronglyMeasurable
    exact hm.prod_swap.integral_prod_right'
  have hBbound : ∀ᵐ r ∂ν, ‖B r‖ ^ 2 ≤ E r := by
    filter_upwards [hX.aestronglyMeasurable.prodMk_right, hXsq.prod_left_ae] with r hr hri
    exact old_axis_angular_bound hA ((memLp_two_iff_integrable_sq_norm hr).mpr hri) hA₁
  have hBformula (r : Ioi (0 : ℝ)) :
      B r = ∫ n : Angle, ∑ a, angularFiber H i n.val a * f (r.val • n.val) a ∂solid := by
    apply integral_congr_ae
    exact .of_forall fun n => by
      simp only [PiLp.inner_apply, RCLike.inner_apply', A, X, packFrame,
        Complex.conj_ofReal]
  have hWrepr : (W ∘ ((↑) : Ioi (0 : ℝ) → ℝ)) =
      ((↑) ⁻¹' I).indicator (fun r : Ioi (0 : ℝ) => (Real.sqrt r.val : ℂ) * r.val * B r) := by
    funext r
    by_cases hr : r.val ∈ I
    · simp [W, hr, hBformula]
    · simp [W, hr]
  have hWsub : AEStronglyMeasurable (W ∘ ((↑) : Ioi (0 : ℝ) → ℝ)) σ := by
    rw [hWrepr]
    have hm : Measurable (fun r : Ioi (0 : ℝ) => (Real.sqrt r.val : ℂ) * r.val) := by
      fun_prop
    exact (hm.aestronglyMeasurable.mul (hB.mono_ac hAc)).indicator (measurable_subtype_coe hI')
  have hWbound : ∀ᵐ r ∂σ, ‖W r.val‖ ^ 2 ≤ M * Z r := by
    filter_upwards [hAc.ae_le hBbound] with r hr
    have hp : 0 < r.val := r.property
    have hZpos : 0 ≤ Z r := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    by_cases hmask : r.val ∈ I
    · have hWr : W r.val = (Real.sqrt r.val : ℂ) * r.val * B r := by
        have he := congrFun hWrepr r
        simpa only [Function.comp_apply, indicator_of_mem (show r ∈ ((↑) ⁻¹' I) from hmask)]
          using he
      rw [hWr, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hp.le,
        mul_pow, mul_pow, Real.sq_sqrt hp.le]
      change _ ≤ M * (r.val ^ 2 * E r)
      calc
        r.val * r.val ^ 2 * ‖B r‖ ^ 2 ≤ r.val * r.val ^ 2 * E r :=
          mul_le_mul_of_nonneg_left hr (mul_nonneg hp.le (sq_nonneg _))
        _ = r.val * (r.val ^ 2 * E r) := mul_assoc _ _ _
        _ ≤ M * (r.val ^ 2 * E r) := mul_le_mul_of_nonneg_right (hmax _ hmask) hZpos
    · simpa only [W, indicator_of_notMem hmask, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using mul_nonneg hM hZpos
  have hWsqSub : Integrable (fun r : Ioi (0 : ℝ) => ‖W r.val‖ ^ 2) σ := by
    apply (hZ.const_mul M).mono' (hWsub.norm.pow 2)
    filter_upwards [hWbound] with r hr
    change ‖(‖W r.val‖ ^ 2 : ℝ)‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hWsqOn : IntegrableOn (fun r : ℝ => ‖W r‖ ^ 2) (Ioi 0) := by
    rw [IntegrableOn, ← map_comap_subtype_coe measurableSet_Ioi,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).integrable_map_iff]
    exact hWsqSub
  have hWsqInd : (Ioi (0 : ℝ)).indicator (fun r => ‖W r‖ ^ 2) =
      (fun r => ‖W r‖ ^ 2) := by
    funext r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hr _
    · simp [hr, W, indicator_of_notMem (fun hi => hr (hpos hi))]
  have hWself : (Ioi (0 : ℝ)).indicator W = W := by
    funext r
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · exact indicator_of_mem hr _
    · simp [hr, W, indicator_of_notMem (fun hi => hr (hpos hi))]
  have hWmeas : AEStronglyMeasurable W volume := by
    rw [← hWself, aestronglyMeasurable_indicator_iff measurableSet_Ioi,
      ← map_comap_subtype_coe measurableSet_Ioi,
      (MeasurableEmbedding.subtype_coe measurableSet_Ioi).aestronglyMeasurable_map_iff]
    exact hWsub
  refine ⟨(memLp_two_iff_integrable_sq_norm hWmeas).mpr (hWsqInd ▸
    hWsqOn.integrable_indicator measurableSet_Ioi), ?_⟩
  calc
    (∫ h, ‖W h‖ ^ 2) = ∫ h in Ioi (0 : ℝ), ‖W h‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ioi, hWsqInd]
    _ = ∫ r : Ioi (0 : ℝ), ‖W r.val‖ ^ 2 ∂σ :=
      (integral_subtype_comap measurableSet_Ioi _).symm
    _ ≤ ∫ r, M * Z r ∂σ := integral_mono_ae hWsqSub (hZ.const_mul M) hWbound
    _ = _ := by rw [integral_const_mul, hZnorm]

private theorem oldAxis_Bplus_plancherel {w : Wave}
    (hw₁ : Integrable w) (hw₂ : MemLp w 2 volume) :
    Integrable (fun t => ‖Driven.Bplus w (-t)‖ ^ 2) ∧
      (∫ t, ‖Driven.Bplus w (-t)‖ ^ 2) = ∫ h, ‖w h‖ ^ 2 := by
  let τ := 2 * Real.pi
  have hτ : 0 < τ := by unfold τ; positivity
  let V : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ hw₂.toLp
  have hV : (V : ℝ → ℂ) =ᵐ[volume] (𝓕⁻ w) :=
    QG.Scalar.Scattering.fourierInv_Lp_ae hw₁ hw₂
  have hsc : -τ⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ.ne')
  have hscale : Measure.QuasiMeasurePreserving (fun t : ℝ => (-τ⁻¹) * t) volume volume := by
    simpa only [smul_eq_mul] using Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hsc
  have hrepr : (fun t => ‖Driven.Bplus w (-t)‖ ^ 2) =ᵐ[volume]
      (fun t => ‖V ((-τ⁻¹) * t)‖ ^ 2 / τ) := by
    filter_upwards [hscale.ae hV] with t ht
    have hKer : (𝓕⁻ w) ((-τ⁻¹) * t) = ∫ h, cis (-t * h) * w h := by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      refine .of_forall fun h => ?_
      have hphase : -2 * Real.pi * h * -((-τ⁻¹) * t) = -t * h := by
        unfold τ
        field_simp [Real.pi_ne_zero]
      simp only [cis, smul_eq_mul, hphase, mul_comm Complex.I]
    rw [ht, hKer, Driven.Bplus, norm_div, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hτ.le]
  have hVin : Integrable (fun x => ‖V x‖ ^ 2) := (Lp.memLp V).integrable_norm_pow (by decide)
  refine ⟨((hVin.comp_smul hsc).div_const τ).congr hrepr.symm, ?_⟩
  rw [integral_congr_ae hrepr, integral_div,
    Measure.integral_comp_mul_left (fun x => ‖V x‖ ^ 2), inv_neg, inv_inv, abs_neg,
    abs_of_pos hτ, smul_eq_mul, mul_comm τ, mul_div_cancel_right₀ _ hτ.ne']
  have hn : ‖V‖ = ‖hw₂.toLp w‖ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm.norm_map _
  rw [oldLp_integral_sq (Lp.memLp V), Lp.toLp_coeFn, hn, oldLp_integral_sq hw₂]

/-- Whole-time Lebesgue energy of the exact positive-frequency phase axis.
The upper frequency bound is in the physical frequency variable of `phAxis`. -/
theorem phAxis_plancherel_bound (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) {g : Amp} (hg : Amplitude g)
    {M : ℝ} (hM : 0 ≤ M) (hmax : ∀ h ∈ I, h ≤ M) :
    Integrable (fun t => ‖phAxis c H i I g t‖ ^ 2) ∧
      (∫ t, ‖phAxis c H i I g t‖ ^ 2) ≤ M * normAmp g ^ 2 := by
  let w : Wave := I.indicator fun h => (Real.sqrt h : ℂ) * radial c H g i h
  let f := dilate c.length⁻¹ g
  have hL : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hf := dilate_valid (inv_pos.mpr hL) hg
  have hpow : (c.length : ℂ) ^ (3 / 2 : ℝ) = ((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    let L : ℝ≥0 := ⟨c.length, hL.le⟩
    change (algebraMap ℝ≥0 ℂ L) ^ (3 / 2 : ℝ) = _
    rw [CFC.rpow_algebraMap]
    change Complex.ofReal (↑(L ^ (3 / 2 : ℝ))) = _
    rw [NNReal.coe_rpow]
    rfl
  have hRad (h : ℝ) : radial c H g i h = h *
      (∫ n : Angle, ∑ a, angularFiber H i n.val a * f (h • n.val) a ∂solid) := by
    have hAng : (∫ n : Angle, ∑ a, angularFiber H i n.val a *
        f (h • n.val) a ∂solid) =
      ((c.length ^ (3 / 2 : ℝ) : ℝ) : ℂ)⁻¹ *
        (∫ n : Angle, ∑ a, angularFiber H i n.val a * g ((h / c.length) • n.val) a ∂solid) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun n => ?_
      simp only [f, dilate, smul_smul, mul_comm c.length⁻¹ h, ← div_eq_mul_inv,
        Real.inv_rpow hL.le, Complex.ofReal_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hAng, radial, hpow]
    ring
  have hW : w = I.indicator (fun h => (Real.sqrt h : ℂ) * h *
      (∫ n : Angle, ∑ a, angularFiber H i n.val a * f (h • n.val) a ∂solid)) := by
    unfold w
    simp only [hRad, mul_assoc]
  obtain ⟨hw₂, hwBound⟩ : MemLp w 2 volume ∧ (∫ h, ‖w h‖ ^ 2) ≤ M * normAmp f ^ 2 := by
    rw [hW]
    exact oldAxis_integrand_bound H i hf hI hpos hM hmax
  have hw₁ : Integrable w := memLp_one_iff_integrable.mp
    (hw₂.mono_exponent_of_measure_support_ne_top (fun h hh => indicator_of_notMem hh _)
      hI.measure_lt_top.ne one_le_two)
  obtain ⟨hi, he⟩ := oldAxis_Bplus_plancherel hw₁ hw₂
  change Integrable (fun t => ‖Driven.Bplus w (-t)‖ ^ 2) ∧
    (∫ t, ‖Driven.Bplus w (-t)‖ ^ 2) ≤ M * normAmp g ^ 2
  have hnorm : normAmp f = normAmp g := by
    simp only [normAmp, f, dilate_pair (inv_pos.mpr hL)]
  rw [hnorm] at hwBound
  exact ⟨hi, he.le.trans hwBound⟩

/-- The literal phase-axis reading belongs to whole-time Lebesgue L². -/
theorem phAxis_memLp (c : Constants) (H : Harmonics) (i : ModeIndex)
    {I : Set ℝ} (hI : IsCompact I) (hpos : I ⊆ Ioi 0) {g : Amp} (hg : Amplitude g) :
    MemLp (fun t => phAxis c H i I g t) 2 volume := by
  have hc : Continuous (fun t => phAxis c H i I g t) := by
    simp_rw [phAxis_eq_pairAmp_calorimeterMode c H i hI hpos hg,
      ← ampLp_inner (calorimeterMode_valid c H i hI hpos _) hg]
    exact (calorimeterMode_continuous c H i hI hpos).inner continuous_const
  obtain ⟨M, hM⟩ := hI.isBounded.subset_closedBall 0
  have hmax (h : ℝ) (hh : h ∈ I) : h ≤ max 0 M := by
    have hm := hM hh
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (show 0 < h from hpos hh).le] at hm
    exact hm.trans (le_max_right _ _)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (phAxis_plancherel_bound c H i hI hpos hg (le_max_left 0 M) hmax).1

end QG.Scalar.Evaporation
