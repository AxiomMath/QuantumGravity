import QG.Spectral.Continuous
import QG.Spectral.Cuts

/-! Convergence of unbounded multiplier graphs under square-integrable tail control. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type*} {l : Filter ι} {A : ι → Spectrum H} {B : Spectrum H}

private def magnitudeHat (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) + 1 - t))

private theorem magnitudeHat_nonneg (n : ℕ) (t : ℝ) : 0 ≤ magnitudeHat n t := le_max_left _ _

private theorem magnitudeHat_le_one (n : ℕ) (t : ℝ) : magnitudeHat n t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private theorem magnitudeHat_eq_one {n : ℕ} {t : ℝ} (ht : t ≤ (n : ℝ)) : magnitudeHat n t = 1 := by
  simp [magnitudeHat, min_eq_left (show 1 ≤ (n : ℝ) + 1 - t by linarith)]

private theorem magnitudeHat_eq_zero {n : ℕ} {t : ℝ} (ht : (n : ℝ) + 1 ≤ t) :
    magnitudeHat n t = 0 := by
  rw [magnitudeHat, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

private def magnitudeCut (n : ℕ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (magnitudeHat n ‖f t‖ : ℂ) * f t

private theorem magnitudeCut_continuous {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) :
    Continuous (magnitudeCut n f) := by
  unfold magnitudeCut magnitudeHat
  fun_prop

private theorem magnitudeCut_eq_self {f : ℝ → ℂ} {n : ℕ} {t : ℝ} (ht : ‖f t‖ ≤ (n : ℝ)) :
    magnitudeCut n f t = f t := by
  simp [magnitudeCut, magnitudeHat_eq_one ht]

private theorem magnitudeCut_le (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ‖magnitudeCut n f t‖ ≤ ‖f t‖ := by
  rw [magnitudeCut, norm_mul, Complex.norm_real, Real.norm_of_nonneg (magnitudeHat_nonneg _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (magnitudeHat_le_one _ _)

private theorem magnitudeCut_bound (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ‖magnitudeCut n f t‖ ≤ (n : ℝ) + 1 := by
  by_cases ht : (n : ℝ) + 1 ≤ ‖f t‖
  · simp [magnitudeCut, magnitudeHat_eq_zero ht]
    positivity
  · exact (magnitudeCut_le n f t).trans (le_of_not_ge ht)

private theorem magnitudeCut_bb {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) :
    IsBoundedBorel (magnitudeCut n f) :=
  ⟨(magnitudeCut_continuous hf n).measurable, (n : ℝ) + 1, magnitudeCut_bound n f⟩

private theorem magnitudeCutMovingLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {xᵢ : ι → H.E} {x : H.E} (hx : Tendsto xᵢ l (𝓝 x))
    {f : ℝ → ℂ} (hf : Continuous f) (n : ℕ) :
    Tendsto (fun i => (A i).bounded (magnitudeCut n f) (xᵢ i)) l
      (𝓝 (B.bounded (magnitudeCut n f) x)) :=
  movingInput
    (fun i => boundedNorm (A i) (magnitudeCut_bb hf n) (by positivity) (magnitudeCut_bound n f))
    (boundedContinuousLimits h (magnitudeCut_continuous hf n) (magnitudeCut_bb hf n)) hx

private theorem magnitudeCut_residual (n : ℕ) (f : ℝ → ℂ) (t : ℝ) :
    ‖f t - magnitudeCut n f t‖ ≤ ‖f t‖ := by
  have he : f t - magnitudeCut n f t = (1 - (magnitudeHat n ‖f t‖ : ℂ)) * f t := by
    rw [magnitudeCut, sub_mul, one_mul]
  rw [he, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (magnitudeHat_le_one _ _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [magnitudeHat_nonneg n ‖f t‖])

private theorem magnitudeCutErrorSq (S : Spectrum H) {f : ℝ → ℂ} (hf : Continuous f)
    {x y : H.E} (hg : Graph (S.mult f) x y) {r : ℝ} {n : ℕ} (hr : r ≤ (n : ℝ)) :
    dist y (S.bounded (magnitudeCut n f) x) ^ 2 ≤
      ∫ t in {t | r < ‖f t‖}, ‖f t‖ ^ 2 ∂S.law x := by
  let g := magnitudeCut n f
  have hg' := magnitudeCut_bb hf n
  have hgsub := hf.measurable.sub hg'.1
  have hrGraph : Graph (S.mult (f - g)) x (y - S.bounded g x) := by
    apply (graphAddIff hgsub hg'.1 (graphBounded S hg' x)).mp
    simpa only [g, sub_add_cancel] using hg
  rw [dist_eq_norm, graphNorm S hgsub hrGraph]
  have hm : MeasurableSet {t | r < ‖f t‖} := measurableSet_lt measurable_const hf.measurable.norm
  rw [← integral_indicator hm]
  refine integral_mono
    ((S.domain (f - g) hgsub x).mp hrGraph.choose)
    (((S.domain f hf.measurable x).mp hg.choose).indicator hm) ?_
  intro t
  by_cases ht : r < ‖f t‖
  · rw [Set.indicator_of_mem (show t ∈ {z | r < ‖f z‖} from ht)]
    exact pow_le_pow_left₀ (norm_nonneg _) (magnitudeCut_residual n f t) 2
  · rw [Set.indicator_of_notMem (show t ∉ {z | r < ‖f z‖} from ht)]
    simp only [Pi.sub_apply, magnitudeCut_eq_self ((le_of_not_gt ht).trans hr),
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

private theorem magnitudeTailVanishes {f : ℝ → ℂ} (hf : Continuous f) {μ : Measure ℝ}
    (hi : Integrable (fun t => ‖f t‖ ^ 2) μ) :
    Tendsto (fun n : ℕ => ∫ t in {t | (n : ℝ) < ‖f t‖}, ‖f t‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have hm (n : ℕ) : MeasurableSet {t | (n : ℝ) < ‖f t‖} :=
    measurableSet_lt measurable_const hf.measurable.norm
  simp_rw [← integral_indicator (hm _)]
  simpa only [integral_zero] using (tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun t => ‖f t‖ ^ 2)
    (fun n => ((hf.measurable.norm.pow_const 2).indicator (hm n)).aestronglyMeasurable)
    hi (fun n => ae_of_all _ fun t => by
      by_cases ht : t ∈ {z | (n : ℝ) < ‖f z‖}
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _)]
      · simp [Set.indicator_of_notMem ht])
    (ae_of_all _ fun t => by
      obtain ⟨m, hm⟩ := exists_nat_ge ‖f t‖
      apply tendsto_atTop_of_eventually_const (i₀ := m)
      intro n hn
      exact Set.indicator_of_notMem (not_lt.mpr (hm.trans (by exact_mod_cast hn))) _))

/-- A continuous spectral multiplier converges on moving graph inputs if the squared
multiplier tails are eventually small. The filter is arbitrary. -/
theorem unboundedGraphLimits
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {f : ℝ → ℂ} (hf : Continuous f)
    {xᵢ yᵢ : ι → H.E} {x y : H.E} (hx : Tendsto xᵢ l (𝓝 x))
    (hA : ∀ᶠ i in l, Graph ((A i).mult f) (xᵢ i) (yᵢ i)) (hB : Graph (B.mult f) x y)
    (htail : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ᶠ i in l,
      (∫ t in {t | R < ‖f t‖}, ‖f t‖ ^ 2 ∂(A i).law (xᵢ i)) ≤ ε) :
    Tendsto yᵢ l (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨R, hR⟩ := htail (d ^ 2) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  have htailB := magnitudeTailVanishes hf ((B.domain f hf.measurable x).mp hB.choose)
  obtain ⟨n, hn, hnTail⟩ :=
    ((eventually_ge_atTop m).and (htailB.eventually_lt_const (show 0 < d ^ 2 by positivity))).exists
  have hRn : R ≤ (n : ℝ) := hm.trans (by exact_mod_cast hn)
  have hh := Metric.tendsto_nhds.mp (magnitudeCutMovingLimits h hx hf n) d hd
  filter_upwards [hR, hA, hh] with i hi hgi hci
  have errA := (magnitudeCutErrorSq (A i) hf hgi hRn).trans hi
  have errB := (magnitudeCutErrorSq B hf hB (le_refl (n : ℝ))).trans hnTail.le
  have errA' := (sq_le_sq₀ dist_nonneg hd.le).mp errA
  have errB' := (sq_le_sq₀ dist_nonneg hd.le).mp errB
  linarith [dist_triangle4_right (yᵢ i) y ((A i).bounded (magnitudeCut n f) (xᵢ i))
    (B.bounded (magnitudeCut n f) x), show 4 * d = ε by ring]


/-- An eventual uniform bound on the fourth moments supplies the square-tail condition
for moving graph inputs. -/
theorem unboundedGraphLimitsOfFourthMoment
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {f : ℝ → ℂ} (hf : Continuous f)
    {xᵢ yᵢ : ι → H.E} {x y : H.E} (hx : Tendsto xᵢ l (𝓝 x))
    (hA : ∀ᶠ i in l, Graph ((A i).mult f) (xᵢ i) (yᵢ i)) (hB : Graph (B.mult f) x y)
    {C : ℝ} (hm : ∀ᶠ i in l, Integrable (fun t => ‖f t‖ ^ 4) ((A i).law (xᵢ i)) ∧
      (∫ t, ‖f t‖ ^ 4 ∂(A i).law (xᵢ i)) ≤ C) :
    Tendsto yᵢ l (𝓝 y) := by
  apply unboundedGraphLimits h hf hx hA hB
  intro ε hε
  let R := Real.sqrt (max C 0 / ε + 1)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRsq : R ^ 2 = max C 0 / ε + 1 :=
    Real.sq_sqrt (by positivity)
  have hRsqPos : 0 < R ^ 2 := by rw [hRsq]; positivity
  refine ⟨R, ?_⟩
  filter_upwards [hA, hm] with i hgi hi
  let μ := (A i).law (xᵢ i)
  let s : Set ℝ := {t | R < ‖f t‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf.measurable.norm
  have hg : Integrable (fun t => ‖f t‖ ^ 2) μ :=
    ((A i).domain f hf.measurable _).mp hgi.choose
  have hmono : (∫ t in s, R ^ 2 * ‖f t‖ ^ 2 ∂μ) ≤ ∫ t in s, ‖f t‖ ^ 4 ∂μ := by
    apply setIntegral_mono_on (hg.const_mul _).integrableOn hi.1.integrableOn hs
    intro t ht
    have ht' : R ≤ ‖f t‖ := (show R < ‖f t‖ from ht).le
    calc
      R ^ 2 * ‖f t‖ ^ 2 ≤ ‖f t‖ ^ 2 * ‖f t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((sq_le_sq₀ hR0 (norm_nonneg _)).mpr ht') (sq_nonneg _)
      _ = ‖f t‖ ^ 4 := by ring
  change (∫ t in s, ‖f t‖ ^ 2 ∂μ) ≤ ε
  apply le_of_mul_le_mul_left _ hRsqPos
  calc
    R ^ 2 * (∫ t in s, ‖f t‖ ^ 2 ∂μ) ≤ ∫ t in s, ‖f t‖ ^ 4 ∂μ := by
      rwa [integral_const_mul] at hmono
    _ ≤ ∫ t, ‖f t‖ ^ 4 ∂μ :=
      setIntegral_le_integral hi.1 (ae_of_all _ fun _ => by positivity)
    _ ≤ C := hi.2
    _ ≤ R ^ 2 * ε := by
      rw [hRsq, add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
      exact (le_max_left C 0).trans (le_add_of_nonneg_right hε.le)

/-- A frequent bound on graph outputs passes to the limiting graph. -/
theorem unboundedLimitBound
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {f : ℝ → ℂ} (hf : Continuous f)
    {xᵢ : ι → H.E} {x : H.E} (hx : Tendsto xᵢ l (𝓝 x)) {C : ℝ}
    (hA : ∃ᶠ i in l, ∃ y, Graph ((A i).mult f) (xᵢ i) y ∧ ‖y‖ ≤ C) :
    ∃ y, Graph (B.mult f) x y ∧ ‖y‖ ≤ C := by
  have hcut (n : ℕ) : ‖B.bounded (magnitudeCut n f) x‖ ≤ C := by
    refine isClosed_Iic.mem_of_frequently_of_tendsto ?_
      (magnitudeCutMovingLimits h hx hf n).norm
    refine hA.mono fun i ⟨_, hi⟩ => ?_
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) hi.2
    rw [graphNorm (A i) (magnitudeCut_continuous hf n).measurable
      (graphBounded (A i) (magnitudeCut_bb hf n) (xᵢ i)), graphNorm (A i) hf.measurable hi.1]
    apply integral_mono
    · exact ((A i).domain _ (magnitudeCut_continuous hf n).measurable _).mp
        (graphBounded (A i) (magnitudeCut_bb hf n) (xᵢ i)).choose
    · exact ((A i).domain f hf.measurable _).mp hi.1.choose
    · exact fun t => pow_le_pow_left₀ (norm_nonneg _) (magnitudeCut_le n f t) 2
  have hl : ∀ᵐ t ∂B.law x, Tendsto (fun n => magnitudeCut n f t) atTop (𝓝 (f t)) := by
    apply ae_of_all
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [bandMem f t] with n hn
    exact (magnitudeCut_eq_self hn).symm
  exact graphOfCutBound hf.measurable
    (fun n => (magnitudeCut_bb hf n).1) hl
    (Frequently.of_forall fun n => ⟨_, graphBounded B (magnitudeCut_bb hf n) x, hcut n⟩)

theorem unboundedDomainOfFrequentlyBoundedGraph
    (h : ∀ v, Tendsto (fun i => (A i).bounded (inverseShift id) v) l
      (𝓝 (B.bounded (inverseShift id) v)))
    {f : ℝ → ℂ} (hf : Continuous f)
    {xᵢ yᵢ : ι → H.E} {x : H.E} (hx : Tendsto xᵢ l (𝓝 x)) {C : ℝ}
    (hA : ∃ᶠ i in l, Graph ((A i).mult f) (xᵢ i) (yᵢ i) ∧ ‖yᵢ i‖ ≤ C) :
    x ∈ (B.mult f).domain := by
  obtain ⟨_, hy, _⟩ := unboundedLimitBound h hf hx (hA.mono fun i hi => ⟨yᵢ i, hi⟩)
  exact hy.choose

end QG.Spectral
