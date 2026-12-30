import QG.Scalar.Scattering.Transport.FieldRadialLocal
import QG.Scalar.Scattering.Delay.StarCarrier
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase

/-! Local strong conjugation limits for the exact symmetric star-width operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private localRadialColumn smooth_localRadialColumn compact_localRadialColumn
  from QG.Scalar.Scattering.Transport.FieldRadialLocal
open private norm_sq_radialL2 from QG.Scalar.Scattering.Radial.RadialFreeLimit
open private continuous_correctionKernel correctionKernel_far
  from QG.Scalar.Scattering.Radial.RadialStarCorrection
open private cis_integral_tendsto from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase

private theorem localPhase_injOn {E : ℝ → ℝ} (hE : ContDiff ℝ 1 E) {a b : ℝ}
    (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0) : InjOn E (Icc a b) := by
  have hdiff := hE.differentiable (by norm_num)
  have hstrict {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      E x ≠ E y := by
    intro he
    obtain ⟨z, hz, hdz⟩ := exists_deriv_eq_slope E hxy
      hE.continuous.continuousOn hdiff.differentiableOn
    rw [he, sub_self, zero_div] at hdz
    exact hder z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hdz
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hstrict hx hy h he).elim
  · exact h
  · exact (hstrict hy hx h he.symm).elim

/-- Changing variables by the phase on the compact interval gives
Riemann–Lebesgue decay for each kernel slice. -/
private theorem localPhase_oscillation {E : ℝ → ℝ} (hE : ContDiff ℝ 1 E) {a b : ℝ}
    (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0) (f : ℝ → ℂ) :
    Tendsto (fun t : ℝ => ∫ y in Icc a b, cis (-(t * E y)) * f y)
      (cocompact ℝ) (𝓝 0) := by
  let A := Icc a b
  let d := deriv E
  have hdiff := hE.differentiable (by norm_num)
  have hinj : InjOn E A := localPhase_injOn hE hder
  let g (y : ℝ) := (E '' A).indicator
    (fun y => let x := Function.invFunOn E A y; (((|d x| : ℝ) : ℂ)⁻¹) * f x) y
  have hm : MeasurableSet (E '' A) := (isCompact_Icc.image hE.continuous).measurableSet
  have hg (x : ℝ) (hx : x ∈ A) : g (E x) = (((|d x| : ℝ) : ℂ)⁻¹) * f x := by
    unfold g
    rw [indicator_of_mem (mem_image_of_mem E hx), hinj.leftInvOn_invFunOn hx]
  refine (cis_integral_tendsto g).congr fun t => ?_
  let G (y : ℝ) := cis (-(t * y)) * g y
  have hG : (E '' A).indicator G = G := by
    funext y
    by_cases hy : y ∈ E '' A
    · exact indicator_of_mem hy _
    · simp only [G, g, indicator_of_notMem hy, mul_zero]
  change (∫ y, G y) = _
  rw [← hG, integral_indicator hm, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun x _ => (hdiff x).hasDerivAt.hasDerivWithinAt) hinj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have hdx : ((|d x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hder x hx))
  change |d x| • G (E x) = cis (-(t * E x)) * f x
  simp only [G, hg x hx, Complex.real_smul]
  rw [show ((|d x| : ℝ) : ℂ) * (cis (-(t * E x)) * (((|d x| : ℝ) : ℂ)⁻¹ * f x)) =
      (((|d x| : ℝ) : ℂ) * ((|d x| : ℝ) : ℂ)⁻¹) * (cis (-(t * E x)) * f x) by ring,
    mul_inv_cancel₀ hdx, one_mul]

private def fieldStarCorrection (ϑ : Cutoff) (E : ℝ → ℝ) (f : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∫ y, (starRadialCorrectionKernel ϑ x y : ℂ) * localRadialColumn E f t y

private theorem fieldStarCorrection_zero_outside (ϑ : Cutoff) (E : ℝ → ℝ) {a b : ℝ}
    {f : ℝ → ℂ} (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) {x : ℝ}
    (hx : x ∉ Icc (a - 1) (b + 1)) : fieldStarCorrection ϑ E f t x = 0 := by
  unfold fieldStarCorrection
  rw [← integral_zero ℝ ℂ]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioo a b
  · have hfar : 1 ≤ |x - y| := by
      by_contra hn
      have hnear := abs_lt.mp (lt_of_not_ge hn)
      exact hx ⟨by linarith [hy.1, hnear.1], by linarith [hy.2, hnear.2]⟩
    simp [correctionKernel_far ϑ hfar]
  · simp [localRadialColumn, hs y hy]

private theorem fieldStarCorrection_pointwise (ϑ : Cutoff) {E : ℝ → ℝ}
    (hE : ContDiff ℝ 1 E) {a b : ℝ} (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0)
    {f : ℝ → ℂ} (hs : ∀ y ∉ Ioo a b, f y = 0) (x : ℝ) :
    Tendsto (fun t : ℝ => fieldStarCorrection ϑ E f t x) (cocompact ℝ) (𝓝 0) := by
  refine (localPhase_oscillation hE hder
    (fun y => (starRadialCorrectionKernel ϑ x y : ℂ) * f y)).congr fun t => ?_
  unfold fieldStarCorrection
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure ℝ))
    (s := Icc a b) (f := fun y => (starRadialCorrectionKernel ϑ x y : ℂ) * localRadialColumn E f t y)
    (fun y hy => by simp [localRadialColumn, hs y (fun h => hy (Ioo_subset_Icc_self h))])
  rw [← he]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  change cis (-(t * E y)) * ((starRadialCorrectionKernel ϑ x y : ℂ) * f y) =
    (starRadialCorrectionKernel ϑ x y : ℂ) * (cis (-(t * E y)) * f y)
  exact mul_left_comm _ _ _

private theorem fieldStarCorrection_norm_sq_tendsto (ϑ : Cutoff) {E : ℝ → ℝ}
    (hE : ContDiff ℝ 1 E) {a b : ℝ} (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hs : ∀ y ∉ Ioo a b, f y = 0) :
    Tendsto (fun t : ℝ => ∫ x, ‖fieldStarCorrection ϑ E f t x‖ ^ 2)
      (cocompact ℝ) (𝓝 0) := by
  let J := Icc (a - 1) (b + 1)
  let A := Icc a b
  let g := fun p : ℝ × ℝ => (starRadialCorrectionKernel ϑ p.1 p.2 : ℂ) * f p.2
  have hg : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_correctionKernel ϑ)).mul
      (hf.continuous.comp continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (J ×ˢ A)).exists_bound_of_continuousOn hg.continuousOn
  have hA : volume A < ⊤ := by
    rw [show A = Icc a b from rfl, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hJ : volume J ≠ ⊤ := by
    rw [show J = Icc (a - 1) (b + 1) from rfl, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hbound (t x : ℝ) (hx : x ∈ J) :
      ‖fieldStarCorrection ϑ E f t x‖ ≤ C * volume.real A := by
    unfold fieldStarCorrection
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) (fun y hy => by
      simp [localRadialColumn, hs y (fun h => hy (Ioo_subset_Icc_self h))])]
    apply norm_setIntegral_le_of_norm_le_const hA
    intro y hy
    rw [localRadialColumn, mul_left_comm, norm_mul, show
      ‖cis (-(t * E y))‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact hC (x, y) ⟨hx, hy⟩
  have hmeas (t : ℝ) : StronglyMeasurable (fieldStarCorrection ϑ E f t) := by
    have hg' : Continuous (fun p : ℝ × ℝ => (starRadialCorrectionKernel ϑ p.1 p.2 : ℂ) *
      localRadialColumn E f t p.2) :=
      (Complex.continuous_ofReal.comp (continuous_correctionKernel ϑ)).mul
        ((smooth_localRadialColumn hE t hf).continuous.comp continuous_snd)
    exact hg'.stronglyMeasurable.integral_prod_right'
  have hintegral (t : ℝ) :
      (∫ x in J, ‖fieldStarCorrection ϑ E f t x‖ ^ 2) =
        ∫ x, ‖fieldStarCorrection ϑ E f t x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fieldStarCorrection_zero_outside ϑ E hs t hx]
    simp
  simp_rw [← hintegral]
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hlim : Tendsto (fun t => ∫ x in J, ‖fieldStarCorrection ϑ E f t x‖ ^ 2)
      (cocompact ℝ) (𝓝 (∫ _x in J, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C * volume.real A) ^ 2)
    · exact Eventually.of_forall fun t => ((hmeas t).norm.pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun t => (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound t x hx) 2
    · exact integrableOn_const hJ
    · exact Eventually.of_forall fun x => by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (fieldStarCorrection_pointwise ϑ hE hder hs x).norm.pow 2
  simpa only [integral_zero] using hlim

private theorem fieldStarCorrection_ae (ϑ : Cutoff) {E : ℝ → ℝ}
    (hE : ContDiff ℝ 1 E) {a b : ℝ} (u : RadialScalarL2) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] localRadialColumn E f t) :
    ((starRadialOperator ϑ u - radialFourierOperator ϑ 1 u : RadialScalarL2) : ℝ → ℂ) =ᵐ[volume]
      fieldStarCorrection ϑ E f t := by
  have hw : WidthValid (some 1) := ⟨zero_lt_one, le_rfl⟩
  filter_upwards [starRadialOperator_principal_L2 ϑ u, radialFourierOperator_principal ϑ hw u,
    Lp.coeFn_sub (starRadialOperator ϑ u) (radialFourierOperator ϑ 1 u)] with x hstar hfixed hx
  let F := fun y => (starRadialCorrectionKernel ϑ x y : ℂ) * localRadialColumn E f t y
  have hF : Integrable F := by
    have hc : Continuous F :=
      (Complex.continuous_ofReal.comp ((continuous_correctionKernel ϑ).comp
        (continuous_const.prodMk continuous_id))).mul (smooth_localRadialColumn hE t hf).continuous
    apply hc.integrable_of_hasCompactSupport
    exact (compact_localRadialColumn E t hs).mul_left
  have hset (ε : ℝ) : MeasurableSet (excision x ε) :=
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet
  have hlim : Tendsto (fun ε => ∫ y in excision x ε, F y) (𝓝[>] 0) (𝓝 (∫ y, F y)) := by
    simp_rw [← integral_indicator (hset _)]
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖F y‖)
    · exact Eventually.of_forall fun ε => hF.aestronglyMeasurable.indicator (hset ε)
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
    · exact hF.norm
    · have hne : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
        rw [ae_iff]
        simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := volume) x
      filter_upwards [hne] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hy.symm)))] with ε hε
      exact (indicator_of_mem (show y ∈ excision x ε from hε) F).symm
  have hdiff : Tendsto (fun ε => ∫ y in excision x ε, F y) (𝓝[>] 0)
      (𝓝 (starRadialOperator ϑ u x - radialFourierOperator ϑ 1 u x)) := by
    refine (hstar.sub hfixed).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change (∫ y in excision x ε, (kernel ϑ none x y : ℂ) * u y) -
      (∫ y in excision x ε, (kernel ϑ (some 1) x y : ℂ) * u y) = _
    rw [← integral_sub (radialSlice_integrable_L2 ϑ (w := none) trivial u x hε)
      (radialSlice_integrable_L2 ϑ hw u x hε)]
    apply integral_congr_ae
    filter_upwards [hu.filter_mono (ae_mono Measure.restrict_le_self)] with y hy
    simp only [F, hy, starRadialCorrectionKernel, Complex.ofReal_sub, sub_mul]
  rw [hx, Pi.sub_apply]
  exact tendsto_nhds_unique hdiff hlim

/-- For fixed cutoff, the conjugated exact star transform converges strongly
on each smooth scalar packet supported in a nonstationary interval. -/
theorem fieldRadialStar (ϑ : Cutoff)
    {E : ℝ → ℝ} (hE : ContDiff ℝ ∞ E) (out : Bool)
    {a b : ℝ} (hab : a < b)
    (hder : ∀ y ∈ Icc a b, deriv E y ≠ 0)
    (u : RadialScalarL2) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0)
    (hu : (u : ℝ → ℂ) =ᵐ[volume] f) :
    ∃ v, Tendsto (fun t : ℝ =>
      let U := trialPhaseIsometry (volume : Measure ℝ)
        (hE.continuous.measurable.const_mul (-t))
      U.symm (starRadialOperator ϑ (U u))) (times out) (𝓝 v) := by
  obtain ⟨v, hv⟩ := fieldRadialLocal ϑ zero_lt_one hE out hab hder u hf hs hu
  let U (t : ℝ) := trialPhaseIsometry (volume : Measure ℝ)
    (hE.continuous.measurable.const_mul (-t))
  let Δ (t : ℝ) := starRadialOperator ϑ (U t u) - radialFourierOperator ϑ 1 (U t u)
  have hEa : ContDiff ℝ 1 E := hE.of_le (by simp)
  have hfa : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hΔ (t : ℝ) : (Δ t : ℝ → ℂ) =ᵐ[volume] fieldStarCorrection ϑ E f t := by
    apply fieldStarCorrection_ae ϑ hEa (U t u) hfa hs
    filter_upwards [trialPhaseIsometry_ae _ (hE.continuous.measurable.const_mul (-t)) u, hu]
      with y hy hyf
    change (U t u : ℝ → ℂ) y = _
    rw [hy, hyf, localRadialColumn, neg_mul]
  have hle : times out ≤ cocompact ℝ := by
    cases out
    · exact atBot_le_cocompact
    · exact atTop_le_cocompact
  have hcor : Tendsto (fun t : ℝ => (U t).symm (Δ t)) (times out) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (Real.continuous_sqrt.tendsto 0).comp
      ((fieldStarCorrection_norm_sq_tendsto ϑ hEa hder hfa hs).mono_left hle)
    rw [Real.sqrt_zero] at h
    refine h.congr fun t => ?_
    have he : ‖Δ t‖ ^ 2 = ∫ x, ‖fieldStarCorrection ϑ E f t x‖ ^ 2 := by
      rw [norm_sq_radialL2]
      exact integral_congr_ae ((hΔ t).mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)
    dsimp only [Function.comp_apply]
    rw [← he, Real.sqrt_sq (norm_nonneg _), (U t).symm.norm_map]
  refine ⟨v, ?_⟩
  have hsum := hv.add hcor
  rw [add_zero] at hsum
  refine hsum.congr fun t => ?_
  change (U t).symm (radialFourierOperator ϑ 1 (U t u)) + (U t).symm (Δ t) =
    (U t).symm (starRadialOperator ϑ (U t u))
  rw [← map_add]
  congr 1
  dsimp only [Δ]
  abel

end QG.Scalar.Scattering
