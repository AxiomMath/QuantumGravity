import QG.Scalar.Scattering.Radial.RadialScalarWaves
import QG.Scalar.Scattering.Radial.RadialPrincipalValue

/-! The regular correction from unit width to the canonical symmetric star width. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

/-- The singularities of the two principal-value kernels coincide near the
diagonal. Their difference is an ordinary kernel. -/
def starRadialCorrectionKernel (ϑ : Cutoff) (x y : ℝ) : ℝ :=
  kernel ϑ none x y - kernel ϑ (some 1) x y

private theorem continuous_correctionKernel (ϑ : Cutoff) :
    Continuous (fun p : ℝ × ℝ => starRadialCorrectionKernel ϑ p.1 p.2) := by
  let star := fun p : ℝ × ℝ => effectiveWidth none p.1 p.2
  have hs : Continuous star := by
    unfold star effectiveWidth
    fun_prop
  have hpos (p : ℝ × ℝ) : 0 < star p := (effectiveWidth_bounds (w := none) trivial p.1 p.2).1
  let d := fun p : ℝ × ℝ => p.1 - p.2
  have hd : Continuous d := continuous_fst.sub continuous_snd
  have harg : Continuous (fun p => d p / star p) := hd.div hs fun p => (hpos p).ne'
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : d p = 0
  · have hcut := (harg.continuousAt (x := p)).eventually (show _ ∈ 𝓝 (d p / star p) from by
      rw [hp, zero_div]
      exact ϑ.near_zero)
    have hcut' := (hd.continuousAt (x := p)).eventually (show _ ∈ 𝓝 (d p) from by
      rw [hp]
      exact ϑ.near_zero)
    have he : (fun q : ℝ × ℝ => (0 : ℝ)) =ᶠ[𝓝 p]
        fun q => starRadialCorrectionKernel ϑ q.1 q.2 := by
      filter_upwards [hcut, hcut'] with q hq hq'
      change ϑ.value (d q / star q) = 1 at hq
      change ϑ.value (d q) = 1 at hq'
      change 0 = ϑ.value (d q / star q) / (Real.pi * d q) -
        ϑ.value (d q / 1) / (Real.pi * d q)
      rw [div_one, hq, hq', sub_self]
    exact continuousAt_const.congr he
  · change ContinuousAt (fun q => ϑ.value (d q / star q) / (Real.pi * d q) -
      ϑ.value (d q / 1) / (Real.pi * d q)) p
    have hden : ContinuousAt (fun q => Real.pi * d q) p :=
      continuousAt_const.mul hd.continuousAt
    exact (((ϑ.smooth 0).continuous.continuousAt.comp harg.continuousAt).div
      hden (mul_ne_zero Real.pi_ne_zero hp)).sub
      (((ϑ.smooth 0).continuous.continuousAt.comp (hd.div_const 1).continuousAt).div
        hden (mul_ne_zero Real.pi_ne_zero hp))

private theorem correctionKernel_far (ϑ : Cutoff) {x y : ℝ} (h : 1 ≤ |x - y|) :
    starRadialCorrectionKernel ϑ x y = 0 := by
  have hz (w : Option ℝ) (hw : WidthValid w) : kernel ϑ w x y = 0 := by
    obtain ⟨hpos, hle⟩ := effectiveWidth_bounds hw x y
    have hlarge : 1 ≤ |(x - y) / effectiveWidth w x y| := by
      rw [abs_div, abs_of_pos hpos, le_div_iff₀ hpos, one_mul]
      exact hle.trans h
    have hval : ϑ.value ((x - y) / effectiveWidth w x y) = 0 := by
      by_contra hn
      have hin := ϑ.support (subset_closure (show _ ∈ Function.support ϑ.value from hn))
      exact hlarge.not_gt (abs_lt.mpr hin)
    simp [kernel, hval]
  rw [starRadialCorrectionKernel, hz none trivial, hz (some 1) ⟨zero_lt_one, le_rfl⟩, sub_self]

/-- Free evolution before applying the regular correction to the star kernel. -/
def starRadialCorrection (ϑ : Cutoff) (v : Space3) (f : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∫ y, (starRadialCorrectionKernel ϑ x y : ℂ) * freeRadialColumn ϑ v f t y

/-- At each output log mass, the regular correction tends to zero in both
time directions for the exact free dispersion. -/
theorem tendsto_starRadialCorrection_pointwise (ϑ : Cutoff) (v : Space3)
    (f : ℝ → ℂ) (x : ℝ) :
    Tendsto (fun t => starRadialCorrection ϑ v f t x) (cocompact ℝ) (𝓝 0) := by
  let g := fun y => (starRadialCorrectionKernel ϑ x y : ℂ) * f y
  have hn : Tendsto (fun t : ℝ => -t) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  refine ((tendsto_logMass_oscillation ϑ v g).comp hn).congr' ?_
  refine Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun y => ?_)
  change cis (-t * (momentumAt ϑ v y).1) * g y =
    (starRadialCorrectionKernel ϑ x y : ℂ) * freeRadialColumn ϑ v f t y
  rw [freeRadialColumn, neg_mul]
  dsimp only [g]
  ring

private theorem starCorrection_zero_outside (ϑ : Cutoff) (v : Space3) {f : ℝ → ℂ}
    {a b : ℝ} (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) :
    ∀ x ∉ Icc (a - 1) (b + 1), starRadialCorrection ϑ v f t x = 0 := by
  intro x hx
  unfold starRadialCorrection
  rw [← integral_zero ℝ ℂ]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ioo a b
  · have hfar : 1 ≤ |x - y| := by
      by_contra hn
      have hnear := abs_lt.mp (lt_of_not_ge hn)
      exact hx ⟨by linarith [hy.1, hnear.1], by linarith [hy.2, hnear.2]⟩
    simp [correctionKernel_far ϑ hfar]
  · simp [freeRadialColumn, hs _ hy]

/-- The regular difference between the canonical star and unit-width
radial kernels tends to zero in scalar Lebesgue log-mass squared norm. -/
private theorem starCorrection_core (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) :
    (∀ t, MemLp (starRadialCorrection ϑ v f t) 2 volume) ∧
    Tendsto (fun t => ∫ x, ‖starRadialCorrection ϑ v f t x‖ ^ 2)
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
      ‖starRadialCorrection ϑ v f t x‖ ≤ C * volume.real A := by
    unfold starRadialCorrection
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) (fun y hy => by
      simp [freeRadialColumn, hs y (fun h => hy (Ioo_subset_Icc_self h))])]
    apply norm_setIntegral_le_of_norm_le_const hA
    intro y hy
    rw [freeRadialColumn, mul_left_comm, norm_mul, show
      ‖cis (-(t * (momentumAt ϑ v y).1))‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact hC (x, y) ⟨hx, hy⟩
  have hmeas (t : ℝ) : StronglyMeasurable (starRadialCorrection ϑ v f t) := by
    have hg' : Continuous (fun p : ℝ × ℝ => (starRadialCorrectionKernel ϑ p.1 p.2 : ℂ) *
      freeRadialColumn ϑ v f t p.2) := by
      refine (Complex.continuous_ofReal.comp (continuous_correctionKernel ϑ)).mul ?_
      exact (freeRadialSchwartz ϑ v t hf hs).continuous.comp continuous_snd
    exact hg'.stronglyMeasurable.integral_prod_right'
  constructor
  · intro t
    have hJm : MeasurableSet J := measurableSet_Icc
    have he : J.indicator (starRadialCorrection ϑ v f t) = starRadialCorrection ϑ v f t := by
      ext x
      by_cases hx : x ∈ J
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, starCorrection_zero_outside ϑ v hs t x hx]
    rw [← he, memLp_indicator_iff_restrict hJm.nullMeasurableSet]
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
      isFiniteMeasure_restrict.mpr hJ
    exact MemLp.of_bound (hmeas t).aestronglyMeasurable (C * volume.real A)
      ((ae_restrict_mem hJm).mono (hbound t))
  have hintegral (t : ℝ) :
      (∫ x in J, ‖starRadialCorrection ϑ v f t x‖ ^ 2) =
        ∫ x, ‖starRadialCorrection ϑ v f t x‖ ^ 2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [starCorrection_zero_outside ϑ v hs t x hx]
    simp
  simp_rw [← hintegral]
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have hlim : Tendsto (fun t => ∫ x in J, ‖starRadialCorrection ϑ v f t x‖ ^ 2)
      (cocompact ℝ) (𝓝 (∫ _x in J, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (C * volume.real A) ^ 2)
    · exact Eventually.of_forall fun t => ((hmeas t).norm.pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun t => (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound t x hx) 2
    · exact integrableOn_const hJ
    · exact Eventually.of_forall fun x => by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
          (tendsto_starRadialCorrection_pointwise ϑ v f x).norm.pow 2
  simpa only [integral_zero] using hlim

private abbrev StarL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The ordinary correction to the unit-width operator on the compact smooth core. -/
def starRadialCorrectionL2 (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) : StarL2 :=
  ((starCorrection_core ϑ v hf hs).1 t).toLp _

/-- The regular difference between the star and unit-width radial kernels
converges strongly to zero on free compact smooth scalar columns. -/
theorem tendsto_starRadialCorrectionL2 (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) :
    Tendsto (starRadialCorrectionL2 ϑ v hf hs) (cocompact ℝ) (𝓝 0) := by
  have he (t : ℝ) : ‖starRadialCorrectionL2 ϑ v hf hs t‖ ^ 2 =
      ∫ x, ‖starRadialCorrection ϑ v f t x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_congr_ae
    filter_upwards [((starCorrection_core ϑ v hf hs).1 t).coeFn_toLp] with x hx
    change RCLike.re (inner ℂ ((starRadialCorrectionL2 ϑ v hf hs t) x)
      ((starRadialCorrectionL2 ϑ v hf hs t) x)) = _
    rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
    change ‖(((starCorrection_core ϑ v hf hs).1 t).toLp _) x‖ ^ 2 = _
    rw [hx]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (Real.continuous_sqrt.tendsto 0).comp (starCorrection_core ϑ v hf hs).2
  rw [Real.sqrt_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- The scalar star principal value on a compact smooth free column. -/
def starRadialOnCore (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) : StarL2 :=
  radialFourierOperator ϑ 1 ((freeRadialSchwartz ϑ v t hf hs).toLp 2 volume) +
    starRadialCorrectionL2 ϑ v hf hs t

/-- This core realization is the exact star-width principal value used on each
scalar half-density column. -/
theorem starRadialOnCore_principal (ϑ : Cutoff) (v : Space3) {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ) :
    ∀ᵐ x : ℝ ∂volume, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ none x y : ℂ) * freeRadialColumn ϑ v f t y)
      (𝓝[>] 0) (𝓝 (starRadialOnCore ϑ v hf hs t x)) := by
  let g := freeRadialSchwartz ϑ v t hf hs
  let T := radialFourierOperator ϑ 1 (g.toLp 2 volume)
  let S := starRadialCorrectionL2 ϑ v hf hs t
  filter_upwards [radialFourierOperator_principal_on_schwartz ϑ zero_lt_one le_rfl g,
    ((starCorrection_core ϑ v hf hs).1 t).coeFn_toLp, Lp.coeFn_add T S] with x hx hS hTS
  let F := fun y => (starRadialCorrectionKernel ϑ x y : ℂ) * g y
  have hF : Integrable F := by
    have hc : Continuous F :=
      (Complex.continuous_ofReal.comp ((continuous_correctionKernel ϑ).comp
        (continuous_const.prodMk continuous_id))).mul g.continuous
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (x - 1) (x + 1))
      isCompact_Icc
    intro y hy
    by_contra hn
    have hfar : 1 ≤ |x - y| := by
      by_contra h
      obtain ⟨hl, hr⟩ := abs_lt.mp (lt_of_not_ge h)
      exact hn ⟨by linarith, by linarith⟩
    exact hy (by simp [F, correctionKernel_far ϑ hfar])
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
  change Tendsto _ _ (𝓝 ((T + S) x))
  change S x = _ at hS
  rw [hTS, Pi.add_apply, hS]
  change Tendsto _ _ (𝓝 (T x + ∫ y, F y))
  refine (hx.add hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
  change (∫ y in excision x ε, (kernel ϑ (some 1) x y : ℂ) * g y) +
      (∫ y in excision x ε, F y) =
    ∫ y in excision x ε, (kernel ϑ none x y : ℂ) * g y
  rw [← integral_add (integrableOn_radial_slice ϑ (w := some 1) ⟨zero_lt_one, le_rfl⟩ x
    g.continuous hε) hF.integrableOn]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [F, starRadialCorrectionKernel, Complex.ofReal_sub]
  ring

/-- On the compact smooth core, the exact canonical star-width principal
value has the same two signed scalar strong limits as the fixed-width operators. -/
theorem starRadialOnCore_free (ϑ : Cutoff) (v : Space3) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : ∀ y ∉ Ioo a b, f y = 0)
    (outgoing : Bool) :
    Tendsto (fun t => starRadialOnCore ϑ v hf hs t -
      (if outgoing then Complex.I else -Complex.I) •
        (freeRadialSchwartz ϑ v t hf hs).toLp 2 volume)
      (if outgoing then atTop else atBot) (𝓝 0) := by
  have hc := tendsto_starRadialCorrectionL2 ϑ v hf hs
  cases outgoing
  · have ht := radialFourierOperator_free_atBot ϑ v zero_lt_one hab hf hs
    simpa only [Bool.false_eq_true, ↓reduceIte, zero_add, starRadialOnCore, sub_add_eq_add_sub,
      add_right_comm] using ht.add (hc.mono_left atBot_le_cocompact)
  · have ht := radialFourierOperator_free_atTop ϑ v zero_lt_one hab hf hs
    simpa only [↓reduceIte, zero_add, starRadialOnCore, sub_add_eq_add_sub,
      add_right_comm] using ht.add (hc.mono_left atTop_le_cocompact)

/-- The return-phase form of the scalar star limit on compact smooth
half-densities. -/
theorem starRadialOnCore_free_conjugates (ϑ : Cutoff) (v : Space3)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ y ∉ Ioo a b, f y = 0) (outgoing : Bool) :
    Tendsto (fun t => freeRadialPhase ϑ v (-t) (starRadialOnCore ϑ v hf hs t))
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) •
        (freeRadialSchwartz ϑ v 0 hf hs).toLp 2 volume)) := by
  let u := (freeRadialSchwartz ϑ v 0 hf hs).toLp 2 volume
  let z := if outgoing then Complex.I else -Complex.I
  have hg (t : ℝ) :
      freeRadialPhase ϑ v t u = (freeRadialSchwartz ϑ v t hf hs).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [freeRadialPhase_ae ϑ v t u, (freeRadialSchwartz ϑ v 0 hf hs).coeFn_toLp 2 volume,
      (freeRadialSchwartz ϑ v t hf hs).coeFn_toLp 2 volume] with y h₁ h₂ h₃
    rw [h₁, h₃, freeRadialColumn]
    change cis (-(t * (momentumAt ϑ v y).1)) * u y = freeRadialColumn ϑ v f t y
    rw [h₂, show freeRadialSchwartz ϑ v 0 hf hs y = freeRadialColumn ϑ v f 0 y from rfl]
    simp [freeRadialColumn, cis]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp (starRadialOnCore_free ϑ v hab hf hs outgoing)) ε hε] with t ht
  rw [dist_zero_right, ← hg t, ← (freeRadialPhase ϑ v (-t)).norm_map,
    map_sub, map_smul, freeRadialPhase_neg_apply] at ht
  simpa only [dist_eq_norm] using ht

/-- A bounded scalar realization of the canonical star core inherits its
signed strong limits on the whole Lebesgue log-mass fibre. -/
theorem starRadialOperator_free_conjugates_of_agreement
    (ϑ : Cutoff) (v : Space3) (T : StarL2 →L[ℂ] StarL2)
    (hT : ∀ {a b : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
      (hs : ∀ y ∉ Ioo a b, f y = 0) (t : ℝ),
      T ((freeRadialSchwartz ϑ v t hf hs).toLp 2 volume) =
        starRadialOnCore ϑ v hf hs t)
    (outgoing : Bool) (u : StarL2) :
    Tendsto (fun t => freeRadialPhase ϑ v (-t) (T (freeRadialPhase ϑ v t u)))
      (if outgoing then atTop else atBot)
      (𝓝 ((if outgoing then Complex.I else -Complex.I) • u)) := by
  let z := if outgoing then Complex.I else -Complex.I
  let l : Filter ℝ := if outgoing then atTop else atBot
  let R (t : ℝ) : StarL2 →L[ℂ] StarL2 :=
    (freeRadialPhase ϑ v (-t)).toContinuousLinearMap ∘L T ∘L
      (freeRadialPhase ϑ v t).toContinuousLinearMap -
        z • ContinuousLinearMap.id ℂ StarL2
  let K := ‖T‖ + ‖z‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound (t : ℝ) (w : StarL2) : ‖R t w‖ ≤ K * ‖w‖ := by
    change ‖freeRadialPhase ϑ v (-t) (T (freeRadialPhase ϑ v t w)) - z • w‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [(freeRadialPhase ϑ v (-t)).norm_map, add_mul]
    apply add_le_add _ (norm_smul_le _ _)
    simpa only [(freeRadialPhase ϑ v t).norm_map] using
      T.le_opNorm (freeRadialPhase ϑ v t w)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top
  obtain ⟨u₀, hdist, hu₀⟩ := Metric.dense_iff.mp hd u r hr
  obtain ⟨f, hf, hfc, hfs⟩ := hu₀
  obtain ⟨M, hM⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let c := max M 0 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hs (y : ℝ) (hy : y ∉ Ioo (-c) c) : f y = 0 := by
    by_contra hne
    have he : |y| ≤ M := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hM (subset_closure hne)
    apply hy
    apply abs_lt.mp
    exact he.trans_lt ((le_max_left M 0).trans_lt (by dsimp [c]; linarith))
  have hg (t : ℝ) :
      freeRadialPhase ϑ v t u₀ = (freeRadialSchwartz ϑ v t hfs hs).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [freeRadialPhase_ae ϑ v t u₀,
      (freeRadialSchwartz ϑ v t hfs hs).coeFn_toLp 2 volume, hf] with y h₁ h₂ h₃
    rw [h₁, h₂, freeRadialColumn, h₃]
    rfl
  have h0 : u₀ = (freeRadialSchwartz ϑ v 0 hfs hs).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [(freeRadialSchwartz ϑ v 0 hfs hs).coeFn_toLp 2 volume, hf] with y h₁ h₂
    rw [h₁, h₂]
    change f y = freeRadialColumn ϑ v f 0 y
    simp [freeRadialColumn, cis]
  have hlim : Tendsto (fun t => freeRadialPhase ϑ v (-t) (starRadialOnCore ϑ v hfs hs t))
      l (𝓝 (z • u₀)) := by
    rw [h0]
    exact starRadialOnCore_free_conjugates ϑ v (by linarith : -c < c) hfs hs outgoing
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with t ht
  rw [dist_eq_norm] at ht ⊢
  change ‖R t u‖ < ε
  have htest : ‖R t u₀‖ < ε / 2 := by
    change ‖freeRadialPhase ϑ v (-t) (T (freeRadialPhase ϑ v t u₀)) - z • u₀‖ < _
    rwa [hg, hT]
  have he : R t u = R t (u - u₀) + R t u₀ := by rw [← map_add, sub_add_cancel]
  have hd' : ‖u - u₀‖ < r := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hdist
  have hk : K * r ≤ ε / 2 := by
    dsimp only [r]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (K+1))).mpr
    nlinarith
  rw [he]
  calc
    ‖R t (u - u₀) + R t u₀‖ ≤ ‖R t (u - u₀)‖ + ‖R t u₀‖ := norm_add_le _ _
    _ < ε := by
      have hn : ‖R t (u - u₀)‖ ≤ ε / 2 := (hbound t (u - u₀)).trans
        ((mul_le_mul_of_nonneg_left hd'.le hK).trans hk)
      linarith

end QG.Scalar.Scattering
