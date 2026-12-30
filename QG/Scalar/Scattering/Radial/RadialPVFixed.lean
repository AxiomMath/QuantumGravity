import QG.Scalar.Scattering.Radial.RadialPVKernelTest
import QG.Scalar.Scattering.Radial.RadialLebesgueWeight

/-! Smooth tests for almost-everywhere sharp principal values. -/

noncomputable section
open Filter MeasureTheory Set Metric Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace
namespace QG.Scalar.Scattering
open QG.Canonical.LogMass

private theorem excision_measurable (x ε : ℝ) : MeasurableSet (excision x ε) :=
  (isOpen_lt continuous_const (continuous_const.sub continuous_id).abs).measurableSet

private theorem norm_kernel_bound (ϑ : Cutoff) {C : ℝ}
    (hC : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    {w : ℝ} (hw : 0 < w) (x y : ℝ) (h : x ≠ y) :
    |kernel ϑ (some w) x y| ≤ C / |x - y| :=
  hC w hw _ (sub_ne_zero.mpr h)

private theorem kernel_zero_far (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {x y : ℝ} (h : 1 ≤ |x - y|) : kernel ϑ (some w) x y = 0 :=
  radialKernelProfile_zero ϑ hw.1 (hw.2.trans h)

/-- The real kernel away from the positive excision radius. -/
private def sharpKernel (ϑ : Cutoff) (w ε x y : ℝ) : ℝ :=
  (excision x ε).indicator (kernel ϑ (some w) x) y

private theorem sharpKernel_measurable (ϑ : Cutoff) (w ε x : ℝ) :
    Measurable (sharpKernel ϑ w ε x) := by
  apply Measurable.indicator _ (excision_measurable x ε)
  have hc : Continuous (fun y : ℝ => ϑ.value ((x - y) / w)) := by
    apply (ϑ.smooth 0).continuous.comp
    fun_prop
  exact hc.measurable.div (by fun_prop)

private theorem exists_kernel_constants (ϑ : Cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|) ∧
      (∀ w > (0 : ℝ), ∀ r ≠ 0, |deriv (radialKernelProfile ϑ w) r| ≤ C / r^2) := by
  obtain ⟨C, hC, h⟩ := radialKernelProfile_bounds ϑ
  exact ⟨C, hC, fun w hw r hr => (h w hw r hr).1, fun w hw r hr => (h w hw r hr).2⟩

private theorem sharpKernel_bound (ϑ : Cutoff) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ) :
    |sharpKernel ϑ w ε x y| ≤ C / ε := by
  by_cases hy : y ∈ excision x ε
  · have h : ε < |x - y| := hy
    rw [sharpKernel, indicator_of_mem hy]
    exact (norm_kernel_bound ϑ hb hw x y
      (sub_ne_zero.mp (abs_pos.mp (hε.trans h)))).trans
        (div_le_div_of_nonneg_left hC hε h.le)
  · simp [sharpKernel, indicator_of_notMem hy, div_nonneg hC hε.le]

private theorem kernel_measurable (ϑ : Cutoff) (w : ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel ϑ (some w) p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => ϑ.value ((p.1 - p.2) / w)) :=
    (ϑ.smooth 0).continuous.comp (by fun_prop)
  exact hc.measurable.div (by fun_prop)

private theorem mem_excision_iff (x ε y : ℝ) :
    y ∈ excision x ε ↔ y ∉ closedBall x ε := by
  simp [excision, mem_closedBall, Real.dist_eq, abs_sub_comm x y]

private theorem integrableOn_bounded {f : ℝ → ℝ} {s : Set ℝ} (hs : volume s ≠ ⊤)
    (hf : Measurable f) {C : ℝ} (hb : ∀ y ∈ s, |f y| ≤ C) (hm : MeasurableSet s) :
    IntegrableOn f s :=
  (integrableOn_const (C := C) hs).mono' hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem hm fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy)

/-- Compute the real transform of a bump using a centered integrand on the
near interval and the ordinary kernel on its complement. -/
private def testValue (ϑ : Cutoff) (w ε x y : ℝ) : ℝ :=
  (∫ z in closedBall y ε, kernel ϑ (some w) y z * (pvBump ε x z - pvBump ε x y)) +
  ∫ z, sharpKernel ϑ w ε y z * pvBump ε x z

private theorem near_bound (ϑ : Cutoff) {C P : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hP : 0 ≤ P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y z : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) :
    |kernel ϑ (some w) y z * (pvBump ε x z - pvBump ε x y)| ≤ C * P / ε^2 := by
  by_cases hy : z = y
  · simpa [hy] using div_nonneg (mul_nonneg hC hP) (sq_nonneg ε)
  rw [abs_mul]
  calc
    _ ≤ (C / |y - z|) * ((P / ε^2) * |z - y|) :=
      mul_le_mul (norm_kernel_bound ϑ hb hw y z (Ne.symm hy))
        (pvBump_lipschitz hp z y) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [abs_sub_comm z y]
      field_simp [(abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy))).ne']

private theorem near_integrable (ϑ : Cutoff) {C P : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hP : 0 ≤ P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) :
    IntegrableOn (fun z => kernel ϑ (some w) y z * (pvBump ε x z - pvBump ε x y))
      (closedBall y ε) := by
  apply integrableOn_bounded measure_closedBall_lt_top.ne ?_
    (fun z _ => near_bound ϑ hC hb hP hw hε x y z hp) measurableSet_closedBall
  exact ((kernel_measurable ϑ w).comp (measurable_const.prodMk measurable_id)).mul
    ((pvBump_smooth ε x).continuous.measurable.sub measurable_const)

private theorem bump_integrable {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (pvBump ε x) :=
  (pvBumpSchwartz ε x hε).integrable.norm.congr (Eventually.of_forall fun y => by
    change ‖pvBumpSchwartz ε x hε y‖ = _
    rw [pvBumpSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (pvBump_nonneg hε x y)])

private theorem far_integrable (ϑ : Cutoff) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ) :
    Integrable (fun z => sharpKernel ϑ w ε y z * pvBump ε x z) := by
  refine ((bump_integrable hε x).const_mul (C / ε)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((sharpKernel_measurable ϑ w ε y).mul
      (pvBump_smooth ε x).continuous.measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pvBump_nonneg hε x z)]
    exact mul_le_mul_of_nonneg_right (sharpKernel_bound ϑ hC hb hw hε y z)
      (pvBump_nonneg hε x z)

private theorem testValue_bound (ϑ : Cutoff) {C P : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hP : 0 ≤ P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) :
    |testValue ϑ w ε x y| ≤ ((2*P+1)*C) / ε := by
  have hnear : |∫ z in closedBall y ε,
      kernel ϑ (some w) y z * (pvBump ε x z - pvBump ε x y)| ≤ 2*C*P/ε := by
    rw [← Real.norm_eq_abs]
    let := (isFiniteMeasure_restrict (μ := (volume : Measure ℝ)) (s := closedBall y ε)).mpr
      measure_closedBall_lt_top.ne
    refine (norm_integral_le_of_norm_le_const (C := C*P/ε^2)
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z _ => by
        rw [Real.norm_eq_abs]
        exact near_bound ϑ hC hb hP hw hε x y z hp)).trans_eq ?_
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity)]
    field_simp
  have hfar : |∫ z, sharpKernel ϑ w ε y z * pvBump ε x z| ≤ C/ε := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((bump_integrable hε x).const_mul (C/ε))
      (Eventually.of_forall fun z => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pvBump_nonneg hε x z)]
      exact mul_le_mul_of_nonneg_right (sharpKernel_bound ϑ hC hb hw hε _ _)
        (pvBump_nonneg hε x z)
    · rw [integral_const_mul, pvBump_integral hε x, mul_one]
  exact (abs_add_le _ _).trans ((add_le_add hnear hfar).trans_eq (by ring))

private theorem integral_eq_zero_of_reflection {a : ℝ} {g : ℝ → ℝ}
    (h : ∀ z, g (2*a-z) = -g z) : ∫ z, g z = 0 := by
  have he := ((volume : Measure ℝ).measurePreserving_sub_left (2*a)).integral_comp
    ((Homeomorph.subLeft (2*a)).toMeasurableEquiv.measurableEmbedding) g
  have hh : (∫ z, g z) = -(∫ z, g z) := by
    rw [← integral_neg]
    exact he.symm.trans (integral_congr_ae (Eventually.of_forall h))
  linarith

private theorem kernel_reflect (ϑ : Cutoff) (w a y z : ℝ) :
    kernel ϑ (some w) (2*a-y) (2*a-z) = -kernel ϑ (some w) y z := by
  simp only [radialKernelProfile_eq, show 2*a-y-(2*a-z) = -(y-z) by ring,
    radialKernelProfile_odd]

private theorem reflect_closedBall (a y ε z : ℝ) :
    2*a-z ∈ closedBall (2*a-y) ε ↔ z ∈ closedBall y ε := by
  simp only [mem_closedBall, Real.dist_eq, show 2*a-z-(2*a-y) = -(z-y) by ring, abs_neg]

private theorem cancel_near (ϑ : Cutoff) (w ε δ y : ℝ) :
    (∫ z in excision y δ ∩ closedBall y ε, kernel ϑ (some w) y z) = 0 := by
  rw [← integral_indicator ((excision_measurable y δ).inter measurableSet_closedBall)]
  apply integral_eq_zero_of_reflection (a := y)
  intro z
  have he : (2*y-z) ∈ excision y δ ∩ closedBall y ε ↔ z ∈ excision y δ ∩ closedBall y ε := by
    have h (r : ℝ) : 2*y-z ∈ closedBall y r ↔ z ∈ closedBall y r := by
      simpa only [show 2*y-y = y by ring] using reflect_closedBall y y r z
    simp only [mem_inter_iff, mem_excision_iff, h]
  have hk := kernel_reflect ϑ w y y z
  rw [show 2*y-y = y by ring] at hk
  by_cases hz : z ∈ excision y δ ∩ closedBall y ε
  · rw [indicator_of_mem (he.mpr hz), indicator_of_mem hz, hk]
  · rw [indicator_of_notMem (fun h => hz (he.mp h)), indicator_of_notMem hz, neg_zero]

private theorem excision_tendsto_integral {f : ℝ → ℝ} (y : ℝ) {μ : Measure ℝ}
    [NullSingletonClass μ] (hf : Integrable f μ) :
    Tendsto (fun δ => ∫ z in excision y δ, f z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ)) := by
  simp_rw [← integral_indicator (excision_measurable y _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
  · exact Eventually.of_forall fun δ => hf.aestronglyMeasurable.indicator (excision_measurable y δ)
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
  · exact hf.norm
  · filter_upwards [μ.ae_ne y] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))))] with δ hδ
    exact (indicator_of_mem (show z ∈ excision y δ from hδ) f).symm

private theorem sharp_mul_integrableOn (ϑ : Cutoff) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) (y : ℝ) {s : Set ℝ} (hs : volume s ≠ ⊤)
    (hm : MeasurableSet s) :
    IntegrableOn (sharpKernel ϑ w δ y) s :=
  integrableOn_bounded hs (sharpKernel_measurable ϑ w δ y)
    (fun z _ => sharpKernel_bound ϑ hC hb hw hδ y z) hm

private theorem testValue_tendsto (ϑ : Cutoff) {C P : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hP : 0 ≤ P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) :
    Tendsto (fun δ => ∫ z in excision y δ, kernel ϑ (some w) y z * pvBump ε x z)
      (𝓝[>] 0) (𝓝 (testValue ϑ w ε x y)) := by
  let b := pvBump ε x
  let K := kernel ϑ (some w) y
  let B := closedBall y ε
  let G := fun z => K z * (b z - b y)
  have hG := near_integrable ϑ hC hb hP hw hε x y hp
  have ht := excision_tendsto_integral y hG
  refine (ht.add tendsto_const_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with δ hδ hδε
  have hm := excision_measurable y δ
  have hnear : IntegrableOn K (excision y δ ∩ B) := by
    have hi := sharp_mul_integrableOn ϑ hC hb hw hδ y (s := B)
      measure_closedBall_lt_top.ne measurableSet_closedBall
    change Integrable ((excision y δ).indicator K) (volume.restrict B) at hi
    rw [integrable_indicator_iff hm, IntegrableOn, Measure.restrict_restrict hm] at hi
    exact hi
  have hcenter : (∫ z in excision y δ ∩ B, G z) = ∫ z in excision y δ ∩ B, K z * b z := by
    have hi := (hG.mono_set (inter_subset_right : excision y δ ∩ B ⊆ B)).add
      (hnear.mul_const (b y))
    have he : (fun z => K z * b z) = fun z => G z + K z * b y := by
      funext z
      dsimp [G]
      ring
    rw [he, integral_add (hG.mono_set inter_subset_right) (hnear.mul_const _),
      integral_mul_const, cancel_near ϑ w ε δ y, zero_mul, add_zero]
  have hfar : IntegrableOn (fun z => K z * b z) (excision y ε) := by
    have hi := far_integrable ϑ hC hb hw hε x y
    convert (integrable_indicator_iff (excision_measurable y ε)).mp
      (show Integrable ((excision y ε).indicator (fun z => K z * b z)) from ?_) using 1
    refine hi.congr (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ excision y ε
    · simp [sharpKernel, hz, K, b]
    · simp [sharpKernel, hz, K, b]
  have hd : Disjoint (excision y δ ∩ B) (excision y ε) :=
    disjoint_left.mpr fun z hz hz' => (mem_excision_iff y ε z).mp hz' hz.2
  have hu : (excision y δ ∩ B) ∪ excision y ε = excision y δ := by
    ext z
    have hsub : excision y ε ⊆ excision y δ := fun _ hz =>
      (show δ < ε from hδε).trans (show ε < _ from hz)
    simp only [mem_union, mem_inter_iff]
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact hsub hz
    · intro hz
      by_cases hs : z ∈ B
      · exact Or.inl ⟨hz, hs⟩
      · exact Or.inr ((mem_excision_iff y ε z).mpr hs)
  have hf : (∫ z, sharpKernel ϑ w ε y z * b z) = ∫ z in excision y ε, K z * b z := by
    rw [← integral_indicator (excision_measurable y ε)]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ excision y ε
    · simp [sharpKernel, hz, K]
    · simp [sharpKernel, hz, K]
  change (∫ z in excision y δ, G z ∂volume.restrict B) +
    (∫ z, sharpKernel ϑ w ε y z * b z) = _
  rw [Measure.restrict_restrict hm, hcenter, hf, ←
    setIntegral_union hd (excision_measurable y ε) ((hG.mono_set inter_subset_right).add
      (hnear.mul_const (b y)) |>.congr (Eventually.of_forall fun z => by dsimp [G]; ring)) hfar, hu]

private theorem testValue_eq_integral (ϑ : Cutoff) {C P : ℝ} (hC : 0 ≤ C)
    (hb : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hP : 0 ≤ P) {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) (hy : ε / 4 ≤ |y - x|) :
    Integrable (fun z => kernel ϑ (some w) y z * pvBump ε x z) ∧
    testValue ϑ w ε x y = ∫ z, kernel ϑ (some w) y z * pvBump ε x z := by
  let f := fun z => kernel ϑ (some w) y z * pvBump ε x z
  have he (z : ℝ) : sharpKernel ϑ w ε y z * pvBump ε x z =
      (excision y ε).indicator f z := by
    by_cases hz : z ∈ excision y ε <;> simp [f, sharpKernel, hz]
  have hι : Integrable ((excision y ε).indicator f) :=
    (far_integrable ϑ hC hb hw hε x y).congr (Eventually.of_forall he)
  have hf := (integrable_indicator_iff (excision_measurable y ε)).mp hι
  have hn : IntegrableOn f (closedBall y ε) := by
    simpa only [pvBump_zero hε hy, sub_zero] using near_integrable ϑ hC hb hP hw hε x y hp
  have hc : excision y ε = (closedBall y ε)ᶜ :=
    Set.ext fun z => mem_excision_iff y ε z
  rw [hc] at hf
  have hfi : Integrable f := by
    rw [← integrableOn_univ, ← union_compl_self (closedBall y ε), integrableOn_union]
    exact ⟨hn, hf⟩
  refine ⟨hfi, ?_⟩
  unfold testValue
  rw [pvBump_zero hε hy, integral_congr_ae (Eventually.of_forall he),
    integral_indicator (excision_measurable y ε), hc, ← integral_add_compl (s := closedBall y ε) measurableSet_closedBall hfi]
  simp only [sub_zero, f]

private theorem testValue_ae (ϑ : Cutoff) (x : ℝ) {w ε : ℝ}
    (hw : WidthValid (some w)) (hε : 0 < ε) :
    (fun y => (testValue ϑ w ε x y : ℂ)) =ᵐ[volume]
      radialFourierOperator ϑ w ((pvBumpSchwartz ε x hε).toLp 2 volume) := by
  obtain ⟨C, hC, hb, _⟩ := exists_kernel_constants ϑ
  obtain ⟨P, hP, hp⟩ := pvBump_weights
  let g := pvBumpSchwartz ε x hε
  filter_upwards [radialFourierOperator_principal_on_schwartz ϑ hw.1 hw.2 g] with y hy
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (testValue_tendsto ϑ hC hb hP hw.1 hε x y fun z => (hp ε hε x z).2))
  have ht' : Tendsto (fun δ => ∫ z in excision y δ, (kernel ϑ (some w) y z : ℂ) * g z)
      (𝓝[>] 0) (𝓝 (testValue ϑ w ε x y : ℂ)) := by
    refine ht.congr' (Eventually.of_forall fun δ => ?_)
    change (↑(∫ z in excision y δ, kernel ϑ (some w) y z * pvBump ε x z) : ℂ) = _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (Eventually.of_forall fun z => ?_)
    rw [Complex.ofReal_mul, show g z = (pvBump ε x z : ℂ) from pvBumpSchwartz_apply ε x z hε]
  exact tendsto_nhds_unique ht' hy

private theorem testValue_reflect (ϑ : Cutoff) {w ε : ℝ} (hw : 0 < w)
    (hε : 0 < ε) (x y : ℝ) :
    testValue ϑ w ε x (2*x-y) = -testValue ϑ w ε x y := by
  obtain ⟨C, hC, hb, _⟩ := exists_kernel_constants ϑ
  obtain ⟨P, hP, hp⟩ := pvBump_weights
  have ht (z : ℝ) := testValue_tendsto ϑ hC hb hP hw hε x z fun t => (hp ε hε x t).2
  apply tendsto_nhds_unique (ht (2*x-y))
  refine (ht y).neg.congr' (Eventually.of_forall fun δ => ?_)
  change -(∫ z in excision y δ, kernel ϑ (some w) y z * pvBump ε x z) =
    ∫ z in excision (2*x-y) δ, kernel ϑ (some w) (2*x-y) z * pvBump ε x z
  rw [← integral_neg, ← integral_indicator (excision_measurable y δ),
    ← integral_indicator (excision_measurable (2*x-y) δ)]
  let f := (excision (2*x-y) δ).indicator
    (fun z => kernel ϑ (some w) (2*x-y) z * pvBump ε x z)
  change _ = ∫ z, f z
  rw [← ((volume : Measure ℝ).measurePreserving_sub_left (2*x)).integral_comp
    ((Homeomorph.subLeft (2*x)).toMeasurableEquiv.measurableEmbedding) f]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  change (excision y δ).indicator (fun z => -(kernel ϑ (some w) y z * pvBump ε x z)) z =
    f (2*x-z)
  have hs : 2*x-z ∈ excision (2*x-y) δ ↔ z ∈ excision y δ := by
    simp only [mem_excision_iff, reflect_closedBall]
  by_cases hz : z ∈ excision y δ
  · rw [indicator_of_mem hz, show f (2*x-z) = _ from indicator_of_mem (hs.mpr hz) _,
      kernel_reflect, pvBump_reflect, neg_mul]
  · rw [indicator_of_notMem hz, show f (2*x-z) = _ from indicator_of_notMem (fun h => hz (hs.mp h)) _]

private theorem testValue_add_sharp_bound (ϑ : Cutoff) {C P : ℝ}
    (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hb₁ : ∀ w > (0 : ℝ), ∀ r ≠ 0, |radialKernelProfile ϑ w r| ≤ C / |r|)
    (hb₂ : ∀ w > (0 : ℝ), ∀ r ≠ 0, |deriv (radialKernelProfile ϑ w) r| ≤ C / r^2)
    {w ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (x y : ℝ)
    (hp : ∀ t, |deriv (pvBump ε x) t| ≤ P / ε^2) :
    |testValue ϑ w ε x y + sharpKernel ϑ w ε x y| ≤
      (4*(2*P+1)*C) * radialPVWeight ε x y := by
  let r := y-x
  let b := pvBump ε x
  by_cases hy : ε < |r|
  · have hr : r ≠ 0 := abs_pos.mp (hε.trans hy)
    have hy' : ε / 4 ≤ |y-x| := by change ε / 4 ≤ |r|; linarith
    obtain ⟨hi, he⟩ := testValue_eq_integral ϑ hC hb₁ hP hw hε x y hp hy'
    have hs : y ∈ excision x ε := by simpa [excision, abs_sub_comm x y] using hy
    rw [he, sharpKernel, indicator_of_mem hs, kernel_skew ϑ (some w) y x, ← sub_eq_add_neg]
    have hrewrite : (∫ z, kernel ϑ (some w) y z * b z) - kernel ϑ (some w) y x =
        ∫ z, (kernel ϑ (some w) y z - kernel ϑ (some w) y x) * b z := by
      simp_rw [sub_mul]
      rw [integral_sub hi ((bump_integrable hε x).const_mul _), integral_const_mul,
        pvBump_integral hε x, mul_one]
    change |(∫ z, kernel ϑ (some w) y z * b z) - kernel ϑ (some w) y x| ≤ _
    rw [hrewrite, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((bump_integrable hε x).const_mul (C*ε/r^2))
      (Eventually.of_forall fun z => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pvBump_nonneg hε x z)]
      by_cases hz : ε / 4 ≤ |z - x|
      · have hzero : pvBump ε x z = 0 := pvBump_zero hε hz
        rw [hzero, mul_zero, mul_zero]
      apply mul_le_mul_of_nonneg_right _ (pvBump_nonneg hε x z)
      have hzy : |z-x| ≤ |r|/2 := by linarith [lt_of_not_ge hz]
      simp only [radialKernelProfile_eq]
      rw [show y-z = r-(z-x) by dsimp [r]; ring]
      refine (radialKernelProfile_difference ϑ hC hw hr hzy (hb₂ w hw)).trans ?_
      rw [show C*ε/r^2 = (4*C/r^2)*(ε/4) by ring]
      exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hz)) (by positivity)
    · rw [integral_const_mul, pvBump_integral hε x, mul_one, radialPVWeight]
      have hsq : (ε + |r|)^2 ≤ 4*r^2 := by
        calc
          _ ≤ (2*|r|)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = _ := by rw [mul_pow, sq_abs]; norm_num
      calc
        C*ε/r^2 = (4*C*ε)/(4*r^2) := by field_simp
        _ ≤ (4*C*ε)/(ε+|r|)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ ≤ (4*(2*P+1)*C) * (ε/(ε+|r|)^2) := by
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          nlinarith [mul_nonneg hP (mul_nonneg hC hε.le)]
  · have hs : y ∉ excision x ε := by simpa [excision, abs_sub_comm x y] using hy
    rw [sharpKernel, indicator_of_notMem hs, add_zero, radialPVWeight]
    refine (testValue_bound ϑ hC hb₁ hP hw hε x y hp).trans ?_
    have he : (ε+|r|)^2 ≤ 4*ε^2 := by
      calc
        _ ≤ (2*ε)^2 := pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_gt hy]) 2
        _ = _ := by ring
    calc
      (2*P+1)*C/ε = (4*(2*P+1)*C*ε)/(4*ε^2) := by field_simp
      _ ≤ (4*(2*P+1)*C*ε)/(ε+|r|)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) he
      _ = _ := by rw [mul_div_assoc]

private theorem testValue_eq_zero_far (ϑ : Cutoff) {w ε : ℝ}
    (hw : WidthValid (some w)) (hε : 0 < ε) (hε₁ : ε ≤ 1) (x y : ℝ) (hy : 2 < |y-x|) :
    testValue ϑ w ε x y = 0 := by
  obtain ⟨C, hC, hb, _⟩ := exists_kernel_constants ϑ
  obtain ⟨P, hP, hp⟩ := pvBump_weights
  rw [(testValue_eq_integral ϑ hC hb hP hw.1 hε x y
    (fun z => (hp ε hε x z).2) (by linarith)).2]
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) (Eventually.of_forall fun z => ?_)).trans
    (integral_zero _ _)
  by_cases hz : ε/4 ≤ |z-x|
  · rw [pvBump_zero hε hz, mul_zero]
  have htri : |y-x| ≤ |y-z| + |z-x| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (y-z) (z-x)
  rw [kernel_zero_far ϑ hw (by linarith [lt_of_not_ge hz]), zero_mul]

private theorem bump_representative_integral (ϑ : Cutoff) (u : StarFibre volume) (x : ℝ)
    {w ε : ℝ} (hw : WidthValid (some w)) (hε : 0 < ε) :
    (∫ y, (pvBump ε x y : ℂ) * radialFourierOperator ϑ w u y) =
      -(∫ y, (testValue ϑ w ε x y : ℂ) * u y) := by
  let g := (pvBumpSchwartz ε x hε).toLp 2 volume
  let T := radialFourierOperator ϑ w
  have h := T.adjoint_inner_left u g
  rw [show T.adjoint = -T from radialFourierOperator_adjoint ϑ w,
    neg_apply, inner_neg_left, L2.inner_def, L2.inner_def] at h
  have h₁ : (∫ y, ⟪g y, T u y⟫_ℂ) = ∫ y, (pvBump ε x y : ℂ) * T u y := by
    apply integral_congr_ae
    filter_upwards [(pvBumpSchwartz ε x hε).coeFn_toLp 2 volume] with y hy
    change g y = _ at hy
    rw [hy, pvBumpSchwartz_apply, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  have h₂ : (∫ y, ⟪T g y, u y⟫_ℂ) = ∫ y, (testValue ϑ w ε x y : ℂ) * u y := by
    apply integral_congr_ae
    filter_upwards [testValue_ae ϑ x hw hε] with y hy
    change (testValue ϑ w ε x y : ℂ) = T g y at hy
    rw [← hy, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  exact h₁.symm.trans (h.symm.trans (congrArg Neg.neg h₂))

private theorem testValue_aestronglyMeasurable (ϑ : Cutoff) (x : ℝ) {w ε : ℝ}
    (hw : WidthValid (some w)) (hε : 0 < ε) :
    AEStronglyMeasurable (testValue ϑ w ε x) volume := by
  have h := (Lp.aestronglyMeasurable
    (radialFourierOperator ϑ w ((pvBumpSchwartz ε x hε).toLp 2 volume)))
  have he := (Complex.continuous_re.comp_aestronglyMeasurable h).congr
    ((testValue_ae ϑ x hw hε).symm.mono fun y hy =>
      (congrArg Complex.re hy).trans (Complex.ofReal_re _))
  exact he

private theorem sharpKernel_reflect (ϑ : Cutoff) (w ε x y : ℝ) :
    sharpKernel ϑ w ε x (2*x-y) = -sharpKernel ϑ w ε x y := by
  have he : 2*x-y ∈ excision x ε ↔ y ∈ excision x ε := by
    have h : 2*x-y ∈ closedBall x ε ↔ y ∈ closedBall x ε := by
      simpa only [show 2*x-x = x by ring] using reflect_closedBall x x ε y
    simp only [mem_excision_iff, h]
  have hk := kernel_reflect ϑ w x x y
  rw [show 2*x-x = x by ring] at hk
  by_cases hy : y ∈ excision x ε
  · rw [sharpKernel, sharpKernel, indicator_of_mem (he.mpr hy), indicator_of_mem hy, hk]
  · rw [sharpKernel, sharpKernel, indicator_of_notMem (fun h => hy (he.mp h)),
      indicator_of_notMem hy, neg_zero]

private theorem integrable_locally_bounded_mul (u : StarFibre volume) (x R : ℝ)
    {g : ℝ → ℝ} (hg : AEStronglyMeasurable g volume) {M : ℝ}
    (hb : ∀ y, |g y| ≤ M) (hs : ∀ y ∉ closedBall x R, g y = 0) :
    Integrable (fun y => (g y : ℂ) * u y) := by
  let B := closedBall x R
  let f := fun y => (g y : ℂ) * u y
  have h : IntegrableOn f B := by
    refine (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall _ _) |>.norm |>.const_mul M).mono' ?_
      (Eventually.of_forall fun y => ?_)
    · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg).restrict.mul
        (Lp.aestronglyMeasurable u).restrict
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  rw [← integrable_indicator_iff measurableSet_closedBall] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    simp [hs y hy]


private theorem local_error_bound (u : StarFibre volume) (x : ℝ) {ε D : ℝ}
    (hε : 0 < ε) {g : ℝ → ℝ}
    (hb : ∀ y, |g y| ≤ D * radialPVWeight ε x y)
    (hs : ∀ y ∉ closedBall x 2, g y = 0) :
    ‖∫ y, (g y : ℂ) * (u y - u x)‖ ≤
      D * (∫ y in closedBall x 2, radialPVWeight ε x y * ‖u y - u x‖) := by
  let B := closedBall x 2
  let A := fun y => radialPVWeight ε x y * ‖u y - u x‖
  have hnorm : IntegrableOn (fun y => ‖u y - u x‖) B :=
    (((Lp.memLp u).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall _ _) |>.sub (integrableOn_const measure_closedBall_lt_top.ne)).norm
  have hA : IntegrableOn A B := by
    refine (hnorm.const_mul (1/ε)).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (show Measurable (radialPVWeight ε x) by unfold radialPVWeight; fun_prop).aestronglyMeasurable.mul
        hnorm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (radialPVWeight_nonneg ε x y hε.le) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [radialPVWeight, div_le_div_iff₀ (by positivity) hε]
      nlinarith [sq_nonneg |y-x|, mul_nonneg hε.le (abs_nonneg (y-x))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
    (fun y hy => by rw [hs y hy, Complex.ofReal_zero, zero_mul]), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hA.const_mul D) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)

private theorem bumpAverage_tendsto (u : StarFibre volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => ∫ y, (pvBump ε x y : ℂ) * u y)
      (𝓝[>] 0) (𝓝 (u x)) := by
  obtain ⟨P, hP, hp⟩ := pvBump_weights
  filter_upwards [radialPVWeight_average_zero u 2] with x hx
  have h : Tendsto (fun ε => (∫ y, (pvBump ε x y : ℂ) * u y) - u x)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun ε => (4*P) * (∫ y in closedBall x 2,
      radialPVWeight ε x y * ‖u y-u x‖)) (𝓝[>] 0) (𝓝 0) from
        by simpa using hx.const_mul (4*P))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with ε hε hε₁
    have hε' : 0 < ε := hε
    have hs (y : ℝ) (hy : y ∉ closedBall x 2) : pvBump ε x y = 0 := by
      apply pvBump_zero hε'
      have h : 2 < |y-x| := lt_of_not_ge (by simpa [mem_closedBall, Real.dist_eq] using hy)
      linarith [show ε < 1 from hε₁]
    have hi := integrable_locally_bounded_mul u x 2 (pvBump_smooth ε x).continuous.aestronglyMeasurable
      (fun y => (hp ε hε' x y).1) hs
    have hconst : ∫ y, (pvBump ε x y : ℂ) * u x = u x := by
      rw [integral_mul_const, integral_complex_ofReal, pvBump_integral hε' x, Complex.ofReal_one, one_mul]
    have he : (∫ y, (pvBump ε x y : ℂ) * u y) - u x =
        ∫ y, (pvBump ε x y : ℂ) * (u y-u x) := by
      have hj : Integrable (fun y => (pvBump ε x y : ℂ) * u x) :=
        ((bump_integrable hε' x).ofReal (𝕜 := ℂ)).mul_const _
      simp_rw [mul_sub]
      rw [integral_sub hi hj, hconst]
    change ‖(∫ y, (pvBump ε x y : ℂ) * u y) - u x‖ ≤ _
    rw [he]
    refine local_error_bound u x hε' (fun y => ?_) hs
    by_cases hy : ε/4 ≤ |y-x|
    · rw [pvBump_zero hε' hy, abs_zero]
      exact mul_nonneg (by positivity) (radialPVWeight_nonneg ε x y hε'.le)
    refine ((hp ε hε' x y).1).trans ?_
    have hsmall : (ε+|y-x|)^2 ≤ 4*ε^2 := by
      calc
        _ ≤ (2*ε)^2 := pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hy]) 2
        _ = _ := by ring
    rw [radialPVWeight]
    calc
      P/ε = (4*P*ε)/(4*ε^2) := by field_simp
      _ ≤ (4*P*ε)/(ε+|y-x|)^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsmall
      _ = _ := by rw [mul_div_assoc]
  simpa only [sub_add_cancel, zero_add] using h.add (tendsto_const_nhds (x := u x))

private theorem sharpIntegral_tendsto (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (u : StarFibre volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => ∫ y, (sharpKernel ϑ w ε x y : ℂ) * u y)
      (𝓝[>] 0) (𝓝 (radialFourierOperator ϑ w u x)) := by
  obtain ⟨C, hC, hb₁, hb₂⟩ := exists_kernel_constants ϑ
  obtain ⟨P, hP, hp⟩ := pvBump_weights
  let T := radialFourierOperator ϑ w
  filter_upwards [radialPVWeight_average_zero u 2, bumpAverage_tendsto (T u)] with x hx ht
  let D := 4*(2*P+1)*C
  have he : Tendsto (fun ε => (∫ y, (sharpKernel ϑ w ε x y : ℂ) * u y) -
      ∫ y, (pvBump ε x y : ℂ) * T u y) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun ε => D * (∫ y in closedBall x 2,
      radialPVWeight ε x y * ‖u y-u x‖)) (𝓝[>] 0) (𝓝 0) from
        by simpa using hx.const_mul D)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 from one_pos))] with ε hε hε₁
    have hε' : 0 < ε := hε
    let S := sharpKernel ϑ w ε x
    let J := testValue ϑ w ε x
    let G := fun y => J y + S y
    have hSm : AEStronglyMeasurable S volume := (sharpKernel_measurable ϑ w ε x).aestronglyMeasurable
    have hJm := testValue_aestronglyMeasurable ϑ x hw hε'
    have hS0 (y : ℝ) (hy : y ∉ closedBall x 2) : S y = 0 := by
      have h : 2 < |x-y| := lt_of_not_ge (by simpa [mem_closedBall, Real.dist_eq, abs_sub_comm] using hy)
      change sharpKernel ϑ w ε x y = 0
      rw [sharpKernel, indicator_of_mem (show y ∈ excision x ε from (show ε < 1 from hε₁).trans
        ((by norm_num : (1 : ℝ) < 2).trans h)), kernel_zero_far ϑ hw (by linarith)]
    have hJ0 (y : ℝ) (hy : y ∉ closedBall x 2) : J y = 0 :=
      testValue_eq_zero_far ϑ hw hε' (le_of_lt hε₁) x y
        (lt_of_not_ge (by simpa [mem_closedBall, Real.dist_eq] using hy))
    have hGi : Integrable G := by
      have hm := hJm.add hSm
      have hloc : IntegrableOn G (closedBall x 2) := by
        let M := ((2*P+1)*C)/ε + C/ε
        refine (integrableOn_const (C := M) measure_closedBall_lt_top.ne).mono'
          hm.restrict (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (testValue_bound ϑ hC hb₁ hP hw.1 hε'
          x y (fun t => (hp ε hε' x t).2)) (sharpKernel_bound ϑ hC hb₁ hw.1 hε' x y))
      rw [← integrable_indicator_iff measurableSet_closedBall] at hloc
      apply hloc.congr (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ closedBall x 2
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        simp only [G, hJ0 y hy, hS0 y hy, add_zero]
    have hG0 : ∫ y, G y = 0 := by
      apply integral_eq_zero_of_reflection (a := x)
      intro y
      simp only [G, J, S, testValue_reflect ϑ hw.1 hε', sharpKernel_reflect, neg_add]
    have hJi := integrable_locally_bounded_mul u x 2 hJm (fun y =>
      testValue_bound ϑ hC hb₁ hP hw.1 hε' x y (fun z => (hp ε hε' x z).2)) hJ0
    have hSi := integrable_locally_bounded_mul u x 2 hSm
      (sharpKernel_bound ϑ hC hb₁ hw.1 hε' x) hS0
    have hcol : (fun y => (G y : ℂ) * u y) =
        fun y => (J y : ℂ) * u y + (S y : ℂ) * u y := by
      funext y
      simp only [G, Complex.ofReal_add, add_mul]
    have hcenter : (∫ y, (S y : ℂ) * u y) - (∫ y, (pvBump ε x y : ℂ) * T u y) =
        ∫ y, (G y : ℂ) * (u y-u x) := by
      change _ - (∫ y, (pvBump ε x y : ℂ) * radialFourierOperator ϑ w u y) = _
      rw [bump_representative_integral ϑ u x hw hε', sub_neg_eq_add]
      have hGu : Integrable (fun y => (G y : ℂ) * u y) := by
        rw [hcol]
        exact hJi.add hSi
      have hGx : Integrable (fun y => (G y : ℂ) * u x) :=
        (hGi.ofReal (𝕜 := ℂ)).mul_const _
      simp_rw [mul_sub]
      rw [integral_sub hGu hGx,
        integral_mul_const, integral_complex_ofReal, hG0, Complex.ofReal_zero, zero_mul, sub_zero,
        hcol, integral_add hJi hSi]
      exact add_comm _ _
    change ‖(∫ y, (S y : ℂ) * u y) - ∫ y, (pvBump ε x y : ℂ) * T u y‖ ≤ _
    rw [hcenter]
    exact local_error_bound u x hε'
      (fun y => testValue_add_sharp_bound ϑ hC hP hb₁ hb₂ hw.1 hε' x y (fun z => (hp ε hε' x z).2))
      (fun y hy => by simp [G, hJ0 y hy, hS0 y hy])
  simpa only [sub_add_cancel, zero_add] using he.add ht

/-- The sharp excisions of the fixed-width kernel converge almost everywhere
on the full complex Lebesgue log-mass fibre. -/
theorem radialFourierOperator_principal (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (u : StarFibre volume) :
    ∀ᵐ x ∂volume, Tendsto (fun ε => ∫ y in excision x ε,
      (kernel ϑ (some w) x y : ℂ) * u y) (𝓝[>] 0) (𝓝 (radialFourierOperator ϑ w u x)) := by
  filter_upwards [sharpIntegral_tendsto ϑ hw u] with x hx
  refine hx.congr' (Eventually.of_forall fun ε => ?_)
  change _ = ∫ y in excision x ε, (kernel ϑ (some w) x y : ℂ) * u y
  rw [← integral_indicator (excision_measurable x ε)]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ excision x ε <;> simp [sharpKernel, hy]

/-- After every positive excision the canonical fixed- or star-width
kernel is absolutely integrable against any scalar log-mass fibre. -/
theorem radialSlice_integrable_L2 (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (u : StarFibre volume) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun y => (kernel ϑ w x y : ℂ) * u y) (excision x ε) := by
  let K := (excision x ε).indicator (kernel ϑ w x)
  obtain ⟨C, hC, hb, _⟩ := exists_kernel_constants ϑ
  have hm : Measurable K := by
    apply Measurable.indicator _ (excision_measurable x ε)
    have hd := (continuous_const.sub continuous_id : Continuous (fun y : ℝ => x - y))
    exact ((ϑ.smooth 0).continuous.measurable.comp
      (hd.measurable.div (continuous_effectiveWidth w x).measurable)).div (by fun_prop)
  have hK (y : ℝ) : |K y| ≤ C/ε := by
    by_cases hy : y ∈ excision x ε
    · have hh : ε < |x - y| := hy
      change |(excision x ε).indicator (kernel ϑ w x) y| ≤ _
      rw [indicator_of_mem hy]
      exact (hb _ (effectiveWidth_bounds hw x y).1 _
        (abs_pos.mp (hε.trans hh))).trans (div_le_div_of_nonneg_left hC hε hh.le)
    · change |(excision x ε).indicator (kernel ϑ w x) y| ≤ _
      rw [indicator_of_notMem hy, abs_zero]
      positivity
  have hs (y : ℝ) (hy : y ∉ closedBall x 1) : K y = 0 := by
    have hfar : 1 ≤ |x - y| := (lt_of_not_ge (show ¬ |x-y| ≤ 1 from by
      simpa [mem_closedBall, Real.dist_eq, abs_sub_comm] using hy)).le
    have hz : kernel ϑ w x y = 0 := radialKernelProfile_zero ϑ (effectiveWidth_bounds hw x y).1
      ((effectiveWidth_bounds hw x y).2.trans hfar)
    change (excision x ε).indicator (kernel ϑ w x) y = 0
    by_cases h : y ∈ excision x ε
    · rw [indicator_of_mem h, hz]
    · rw [indicator_of_notMem h]
  rw [← integrable_indicator_iff (excision_measurable x ε)]
  refine (integrable_locally_bounded_mul u x 1 hm.aestronglyMeasurable hK hs).congr
    (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ excision x ε <;> simp [K, hy]

end QG.Scalar.Scattering
