import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakNeighborMotion
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF

/-! The Gaussian input to the two neighboring peak entropy tests. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical Topology ENNReal NNReal ComplexConjugate ComplexOrder Matrix

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The finite actual path law of the unshifted score divided by the radius
and centered by the deterministic finite score location. -/
def thermalPeakCenteredScoreLaw (hR : 0 < R) (cut : ℕ) (center : ℝ) : ProbabilityMeasure ℝ :=
  ⟨∑ π : Path t, ENNReal.ofReal (probability t π) •
    Measure.dirac (thermalPeakScore t cut 0 π / R - center), ⟨by
      simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem
        (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun π _ => path_probability_nonneg t hR π),
        path_probability_sum t hR, ENNReal.ofReal_one]⟩⟩

theorem thermalPeakCenteredScoreLaw_apply (hR : 0 < R) (cut : ℕ) (center : ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) :
    (thermalPeakCenteredScoreLaw t hR cut center : Measure ℝ).real S =
      pathEventWeight t (fun π => thermalPeakScore t cut 0 π / R - center ∈ S) := by
  rw [measureReal_def]
  change ((∑ π : Path t, ENNReal.ofReal (probability t π) •
    Measure.dirac (thermalPeakScore t cut 0 π / R - center)) S).toReal = _
  rw [Measure.finsetSum_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun π _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases hπ : thermalPeakScore t cut 0 π / R - center ∈ S
    · simp only [hπ, indicator_of_mem, Pi.one_apply, mul_one, ite_true,
        ENNReal.toReal_ofReal (path_probability_nonneg t hR π)]
    · simp [hπ]
  · intro π _
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases hπ : thermalPeakScore t cut 0 π / R - center ∈ S <;> simp [hπ]

/-- Both endpoint conventions for the same finite score CDF. The two
versions allow closed tie windows and survival events that include ties. -/
def thermalPeakGaussianComparison (cut : ℕ) (center : ℝ) (variance : ℝ≥0) (error : ℝ) : Prop :=
  ∀ y : ℝ,
    |pathEventWeight t (fun π => thermalPeakScore t cut 0 π / R - center ≤ y) -
      cdf (gaussianReal 0 variance) y| ≤ error ∧
    |pathEventWeight t (fun π => thermalPeakScore t cut 0 π / R - center < y) -
      cdf (gaussianReal 0 variance) y| ≤ error

/-- A uniform density bound for the centered Gaussian reference. -/
def thermalPeakGaussianDensityBound (variance : ℝ≥0) : ℝ :=
  (Real.sqrt (2 * Real.pi * variance))⁻¹

private theorem score_gaussianDensityBound_nonneg (variance : ℝ≥0) :
    0 ≤ thermalPeakGaussianDensityBound variance := by
  unfold thermalPeakGaussianDensityBound
  positivity

private theorem score_gaussianWindow {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 v).real (Icc a b) ≤ thermalPeakGaussianDensityBound v * (b - a) := by
  let K := thermalPeakGaussianDensityBound v
  have hpdf (x : ℝ) : gaussianPDFReal 0 v x ≤ K := by
    unfold gaussianPDFReal K thermalPeakGaussianDensityBound
    exact mul_le_of_le_one_right (score_gaussianDensityBound_nonneg v)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hG (x : ℝ) : 0 ≤ gaussianPDFReal 0 v x := gaussianPDFReal_nonneg _ _ _
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (integral_nonneg hG)]
  calc
    _ ≤ ∫ _ : ℝ in Icc a b, K := setIntegral_mono_on
      (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
      (fun x _ => hpdf x)
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

private theorem score_gaussianCdf_sub {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 v) b - cdf (gaussianReal 0 v) a ≤
      thermalPeakGaussianDensityBound v * (b - a) := by
  have hd : Disjoint (Iic a) (Ioc a b) :=
    Set.disjoint_left.mpr (fun x hx hy => (not_lt_of_ge hx) hy.1)
  rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hab, measureReal_union hd measurableSet_Ioc,
    add_sub_cancel_left]
  exact (measureReal_mono Ioc_subset_Icc_self).trans (score_gaussianWindow hv hab)

private theorem score_gaussianIio {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal 0 v).real (Iio x) = cdf (gaussianReal 0 v) x := by
  let := nullSingletonClass_gaussianReal (μ := 0) hv
  have hd : Disjoint (Iio x) ({x} : Set ℝ) := by
    rw [disjoint_singleton_right]
    simp
  rw [cdf_eq_real, ← Iio_union_right, measureReal_union hd (measurableSet_singleton x)]
  simp [measureReal_def]

private theorem score_uniform_cdf {ι : Type*} {L : Filter ι} {Q : ι → ℝ → ℝ} {G : ℝ → ℝ}
    (hQ : ∀ i, Monotone (Q i)) (hQ₀ : ∀ i x, 0 ≤ Q i x) (hQ₁ : ∀ i x, Q i x ≤ 1)
    (hG : Monotone G) (hG₀ : ∀ x, 0 ≤ G x) (hG₁ : ∀ x, G x ≤ 1)
    (hleft : Tendsto G atBot (𝓝 0)) (hright : Tendsto G atTop (𝓝 1))
    (hpoint : ∀ x, Tendsto (fun i => Q i x) L (𝓝 (G x)))
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hKbound : ∀ x y, x ≤ y → G y - G x ≤ K * (y - x)) :
    ∀ᶠ i in L, ∀ x : ℝ, |Q i x - G x| ≤ ε := by
  let r := ε / (2 * (K + 1))
  have hr : 0 < r := by unfold r; positivity
  have hKr : K * (2 * r) ≤ ε := by
    unfold r
    have hden : 0 < K + 1 := by linarith
    rw [show K * (2 * (ε / (2 * (K + 1)))) = (K * ε) / (K + 1) by field_simp]
    exact (div_le_iff₀ hden).mpr (by nlinarith only [hε])
  have hKr' : K * (2 * r) ≤ ε / 2 + ε / 2 := hKr.trans_eq (by ring)
  let s := r / 2
  have hs : 0 < s := half_pos hr
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp (hleft.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp
    (hright.eventually (lt_mem_nhds (show 1 - ε / 2 < (1 : ℝ) by linarith)))
  let U (x : ℝ) := Ioo (x - s) (x + s)
  obtain ⟨J, hJ⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo)
    (s := Icc lo hi) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, by exact ⟨by linarith, by linarith⟩⟩)
  have hclose (x : ℝ) : ∀ᶠ i in L, |Q i x - G x| < ε / 2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hpoint x) (ε / 2) (half_pos hε)
  have hJclose := (eventually_all_finset J).mpr
    (fun x _ => (hclose (x - s)).and (hclose (x + s)))
  filter_upwards [hclose lo, hclose hi, hJclose] with i hil hih hJclose x
  rcases le_or_gt x lo with hx | hx
  · have h1 := (abs_lt.mp hil).2
    have h2 := hQ i hx
    have h3 := hG hx
    have h4 := hlo lo le_rfl
    exact abs_le.mpr ⟨by linarith [hQ₀ i x], by linarith [hG₀ x]⟩
  rcases le_or_gt hi x with hxx | hxx
  · have h1 := (abs_lt.mp hih).1
    have h2 := hQ i hxx
    have h3 := hG hxx
    have h4 := hhi hi le_rfl
    exact abs_le.mpr ⟨by linarith [hG₁ x], by linarith [hQ₁ i x]⟩
  obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp (hJ ⟨hx.le, hxx.le⟩)
  have hL := (hJclose j hj).1
  have hR := (hJclose j hj).2
  have hQlo := hQ i (show j - s ≤ x from hjx.1.le)
  have hQhi := hQ i (show x ≤ j + s from hjx.2.le)
  have hGlo := hKbound _ _ hjx.1.le
  have hGhi := hKbound _ _ hjx.2.le
  have hwidth : K * r ≤ ε / 2 := by nlinarith only [hKr']
  have hleftWidth : K * (x - (j - s)) ≤ K * r := by
    apply mul_le_mul_of_nonneg_left _ hK
    have h := hjx.2
    unfold s at h ⊢
    linarith
  have hrightWidth : K * (j + s - x) ≤ K * r := by
    apply mul_le_mul_of_nonneg_left _ hK
    have h := hjx.1
    unfold s at h ⊢
    linarith
  exact abs_le.mpr ⟨by linarith only [hQlo, hGlo, (abs_lt.mp hL).1, hleftWidth.trans hwidth],
    by linarith only [hQhi, hGhi, (abs_lt.mp hR).2, hrightWidth.trans hwidth]⟩

/-- Weak convergence of the actual centered path scores to a nondegenerate
Gaussian gives a uniform CDF error, including at varying thresholds. -/
theorem thermalPeakGaussianComparison_eventually_of_tendsto
    {ι : Type*} (L : Filter ι) (scale : ι → ℝ) (hpos : ∀ i, 0 < scale i)
    (s : ι → ℕ) (t : ∀ i, Schedule F d (scale i) (s i)) (cut : ι → ℕ) (center : ι → ℝ)
    {v : ℝ≥0} (hv : v ≠ 0)
    (hweak : Tendsto (fun i => thermalPeakCenteredScoreLaw (t i) (hpos i) (cut i) (center i)) L
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, thermalPeakGaussianComparison (t i) (cut i) (center i) v ε := by
  let G := gaussianReal 0 v
  let μ (i : ι) := (thermalPeakCenteredScoreLaw (t i) (hpos i) (cut i) (center i) : Measure ℝ)
  let := nullSingletonClass_gaussianReal (μ := 0) hv
  have hp (S : Set ℝ) (hs : G (frontier S) = 0) :
      Tendsto (fun i => (μ i).real S) L (𝓝 (G.real S)) := by
    have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak (E := S)
      (by change (G (frontier S)).toNNReal = 0; simp [hs])
    exact (NNReal.continuous_coe.tendsto _).comp h
  have hc (x : ℝ) : Tendsto (fun i => (μ i).real (Iic x)) L (𝓝 (cdf G x)) := by
    rw [cdf_eq_real]
    exact hp _ (by simp only [frontier_Iic, G, measure_singleton])
  have ho (x : ℝ) : Tendsto (fun i => (μ i).real (Iio x)) L (𝓝 (cdf G x)) := by
    rw [← score_gaussianIio hv]
    exact hp _ (by simp only [frontier_Iio, G, measure_singleton])
  have hclosed := score_uniform_cdf (Q := fun i x => (μ i).real (Iic x))
    (fun i _ _ h => measureReal_mono (Iic_subset_Iic.mpr h))
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (monotone_cdf G) (cdf_nonneg G) (cdf_le_one G) (tendsto_cdf_atBot G) (tendsto_cdf_atTop G)
    hc (score_gaussianDensityBound_nonneg v) hε (fun _ _ h => score_gaussianCdf_sub hv h)
  have hopen := score_uniform_cdf (Q := fun i x => (μ i).real (Iio x))
    (fun i _ _ h => measureReal_mono (Iio_subset_Iio h))
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (monotone_cdf G) (cdf_nonneg G) (cdf_le_one G) (tendsto_cdf_atBot G) (tendsto_cdf_atTop G)
    ho (score_gaussianDensityBound_nonneg v) hε (fun _ _ h => score_gaussianCdf_sub hv h)
  filter_upwards [hclosed, hopen] with i hclosed hopen x
  rw [show pathEventWeight (t i) (fun π =>
      thermalPeakScore (t i) (cut i) 0 π / scale i - center i ≤ x) = (μ i).real (Iic x)
      from (thermalPeakCenteredScoreLaw_apply (t i) (hpos i) (cut i) (center i) _ measurableSet_Iic).symm,
    show pathEventWeight (t i) (fun π =>
      thermalPeakScore (t i) (cut i) 0 π / scale i - center i < x) = (μ i).real (Iio x)
      from (thermalPeakCenteredScoreLaw_apply (t i) (hpos i) (cut i) (center i) _ measurableSet_Iio).symm]
  exact ⟨hclosed x, hopen x⟩

variable {A : Type} [Fintype A]

/-- The actual finite return probability averaged over the independent old columns. -/
def thermalPeakOldReturn (cut : ℕ) (p : A → ℝ) : ℝ :=
  ∑ j, p j * pathEventWeight t (fun π => 0 ≤ thermalPeakScore t cut (-Real.log (p j)) π / R)

/-- The Gaussian prediction evaluated at each actual old-column surprisal. -/
def thermalPeakOldGaussianReturn (p : A → ℝ) (center : ℝ) (variance : ℝ≥0) : ℝ :=
  ∑ j, p j * (1 - cdf (gaussianReal 0 variance) (Real.log (p j) / R - center))

/-- The prediction can also be evaluated directly as a centered Gaussian
CDF at the old surprisal plus the finite score center. -/
theorem thermalPeakOldGaussianReturn_eq_cdf (p : A → ℝ) (center : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    thermalPeakOldGaussianReturn (R := R) p center v =
      ∑ j, p j * cdf (gaussianReal 0 v) (center - Real.log (p j) / R) := by
  unfold thermalPeakOldGaussianReturn
  refine Finset.sum_congr rfl fun j _ => congrArg (p j * ·) ?_
  let y := Real.log (p j) / R - center
  let μ := gaussianReal 0 v
  rw [show center - Real.log (p j) / R = -y by unfold y; ring]
  change 1 - cdf μ y = cdf μ (-y)
  have hcomp := measureReal_add_measureReal_compl (μ := μ) (measurableSet_Iio (a := y))
  rw [compl_Iio] at hcomp
  rw [← score_gaussianIio hv, cdf_eq_real]
  have hmap : μ.map (fun x => -x) = μ := by
    unfold μ
    rw [gaussianReal_map_neg, neg_zero]
  have hs : μ.real (Iic (-y)) = μ.real (Ici y) := by
    calc
      _ = (μ.map (fun x => -x)).real (Iic (-y)) := by rw [hmap]
      _ = _ := by
        rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
  have hprob : μ.real univ = 1 := by simp [μ, measureReal_def]
  rw [hs]
  rw [hprob] at hcomp
  linarith only [hcomp]

/-- The old-column-weighted tie mass at a radius in normalized score units. -/
def thermalPeakOldTieWeight (cut : ℕ) (p : A → ℝ) (radius : ℝ) : ℝ :=
  ∑ j, p j * pathEventWeight t (fun π =>
    |thermalPeakScore t cut (-Real.log (p j)) π / R| ≤ radius)

private theorem score_old_normalized (cut : ℕ) (center p : ℝ) (π : Path t) :
    thermalPeakScore t cut (-Real.log p) π / R =
      (thermalPeakScore t cut 0 π / R - center) - (Real.log p / R - center) := by
  unfold thermalPeakScore
  ring

private theorem score_event_compl (hR : 0 < R) (P : Path t → Prop) :
    pathEventWeight t (fun π => ¬ P π) = 1 - pathEventWeight t P := by
  rw [← path_probability_sum t hR]
  unfold pathEventWeight
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun π _ => by by_cases h : P π <;> simp [h]

private theorem score_event_diff (P Q : Path t → Prop) (hQP : ∀ π, Q π → P π) :
    pathEventWeight t (fun π => P π ∧ ¬ Q π) = pathEventWeight t P - pathEventWeight t Q := by
  unfold pathEventWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases hQ : Q π
  · simp [hQ, hQP π hQ]
  · by_cases hP : P π <;> simp [hP, hQ]

private theorem score_weighted_abs_le (p f g : A → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hp₁ : ∑ j, p j = 1) {e : ℝ} (he : ∀ j, |f j - g j| ≤ e) :
    |(∑ j, p j * f j) - ∑ j, p j * g j| ≤ e := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, p j * e := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_nonneg (hp j)]
      exact mul_le_mul_of_nonneg_left (he j) (hp j)
    _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]

/-- The CDF error controls the old-column-averaged return and the closed
fluctuation-scale tie window, uniformly over every finite old alphabet. -/
theorem thermalPeakOldGaussian_tests (hR : 0 < R) (cut : ℕ) (p : A → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) {center e radius : ℝ} {variance : ℝ≥0}
    (hv : variance ≠ 0) (hr : 0 ≤ radius)
    (hgauss : thermalPeakGaussianComparison t cut center variance e) :
    |thermalPeakOldReturn t cut p - thermalPeakOldGaussianReturn (R := R) p center variance| ≤ e ∧
    thermalPeakOldTieWeight t cut p radius ≤
      2 * thermalPeakGaussianDensityBound variance * radius + 2 * e := by
  let X (π : Path t) := thermalPeakScore t cut 0 π / R - center
  let G := cdf (gaussianReal 0 variance)
  let θ (j : A) := Real.log (p j) / R - center
  constructor
  · apply score_weighted_abs_le p _ _ hp hp₁
    intro j
    have hs (π : Path t) :
        0 ≤ thermalPeakScore t cut (-Real.log (p j)) π / R ↔ ¬ X π < θ j := by
      rw [score_old_normalized t cut center]
      exact sub_nonneg.trans not_lt.symm
    simp_rw [hs]
    rw [score_event_compl t hR, sub_sub_sub_cancel_left, abs_sub_comm]
    exact (hgauss (θ j)).2
  · have hwindow (j : A) :
        pathEventWeight t (fun π => |thermalPeakScore t cut (-Real.log (p j)) π / R| ≤ radius) ≤
          2 * thermalPeakGaussianDensityBound variance * radius + 2 * e := by
      have hw (π : Path t) :
          |thermalPeakScore t cut (-Real.log (p j)) π / R| ≤ radius ↔
            X π ≤ θ j + radius ∧ ¬ X π < θ j - radius := by
        rw [score_old_normalized t cut center, abs_le, not_lt]
        constructor <;> intro h <;> exact ⟨by linarith only [h.1, h.2], by linarith only [h.1, h.2]⟩
      simp_rw [hw]
      have hab : θ j - radius ≤ θ j + radius := by linarith
      rw [score_event_diff t _ _ (fun π hπ => hπ.le.trans hab)]
      have hhi := abs_le.mp (hgauss (θ j + radius)).1
      have hlo := abs_le.mp (hgauss (θ j - radius)).2
      have hG := score_gaussianCdf_sub hv hab
      rw [show θ j + radius - (θ j - radius) = 2 * radius by ring] at hG
      linarith only [hhi.2, hlo.1, hG]
    calc
      _ ≤ ∑ j, p j * (2 * thermalPeakGaussianDensityBound variance * radius + 2 * e) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwindow j) (hp j)
      _ = _ := by rw [← Finset.sum_mul, hp₁, one_mul]

private theorem score_finite_slopes {Ω : Type*} [Fintype Ω]
    (w X : Ω → ℝ) (hw : ∀ π, 0 ≤ w π) (hw₁ : ∑ π, w π = 1)
    {a b u e tie : ℝ} (hu : 0 < u) (hab : 0 < a + b)
    (htie : (∑ π, if |X π| ≤ (a + b) * u then w π else 0) ≤ tie)
    (hplus : -a * u + (∑ π, w π * min (X π + (a + b) * u) 0) -
      (∑ π, w π * min (X π) 0) ≤ e)
    (hminus : a * u + (∑ π, w π * min (X π + (a + b) * (-u)) 0) -
      (∑ π, w π * min (X π) 0) ≤ e) :
    |(∑ π, if 0 ≤ X π then w π else 0) - b / (a + b)| ≤ e / (u * (a + b)) + tie := by
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let μ : Measure Ω := ∑ π : Ω, ENNReal.ofReal (w π) • Measure.dirac π
  have hmeasure (s : Set Ω) : μ s = ENNReal.ofReal (∑ π, if π ∈ s then w π else 0) := by
    rw [show μ s = (∑ π : Ω, ENNReal.ofReal (w π) • Measure.dirac π) s from rfl,
      Measure.finsetSum_apply, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun π _ => ?_
      rw [Measure.smul_apply, Measure.dirac_apply' _ (show MeasurableSet s from trivial)]
      by_cases hh : π ∈ s <;> simp [hh, Set.indicator]
    · exact fun π _ => by split_ifs <;> first | exact hw π | exact le_rfl
  let : IsProbabilityMeasure μ := ⟨by rw [hmeasure]; simp only [mem_univ, ite_true, hw₁,
    ENNReal.ofReal_one]⟩
  have hmass (s : Set Ω) : μ.real s = ∑ π, if π ∈ s then w π else 0 := by
    rw [measureReal_def, hmeasure, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun π _ => by split_ifs <;> first | exact hw π | exact le_rfl
  have hint (f : Ω → ℝ) : ∫ π, f π ∂μ = ∑ π, w π * f π := by
    unfold μ
    rw [integral_finsetSum_measure (fun π _ => (integrable_dirac (by simp)).smul_measure (by simp))]
    apply Finset.sum_congr rfl
    intro π _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw π), smul_eq_mul]
  have hX : Integrable X μ := by
    unfold μ
    exact integrable_finsetSum_measure.mpr (fun π _ => (integrable_dirac (by simp)).smul_measure (by simp))
  let z := (a + b) * u
  have hz : 0 < z := mul_pos hab hu
  have htie' : μ.real {π | |X π| ≤ z} ≤ (tie / z) * z := by
    rw [div_mul_cancel₀ _ hz.ne', hmass]
    exact htie
  have h := nearPeak_probability_error μ X measurable_from_top hX hu hab htie'
    (by simpa only [hint, add_zero] using hplus)
    (by simpa only [hint, add_zero] using hminus)
  have hcomp : 1 - μ.real {π | X π < 0} = ∑ π, if 0 ≤ X π then w π else 0 := by
    rw [hmass, ← hw₁, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hh : X π < 0 <;> simp [hh, not_le.mpr, le_of_not_gt]
  rw [hcomp] at h
  refine h.trans_eq ?_
  unfold z
  field_simp

private theorem score_product_sum (p : A → ℝ) (f : A → Path t → ℝ) :
    (∑ π : A × Path t, (p π.1 * probability t π.2) * f π.1 π.2) =
      ∑ j, p j * ∑ π, probability t π * f j π := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum, mul_assoc]

private theorem score_product_event (p : A → ℝ) (P : A → Path t → Prop) :
    (∑ π : A × Path t, if P π.1 π.2 then p π.1 * probability t π.2 else 0) =
      ∑ j, p j * pathEventWeight t (P j) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pathEventWeight, Finset.mul_sum, mul_ite, mul_zero]

/-- Both entropy slope tests bound the actual and Gaussian-predicted return
probabilities against the local capacity and production ratio. -/
theorem thermalPeakOldReturn_near_peak (hR : 0 < R) (cut : ℕ) (p : A → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp₁ : ∑ j, p j = 1) {center e u a b loss : ℝ} {variance : ℝ≥0}
    (hv : variance ≠ 0) (hu : 0 < u) (hab : 0 < a + b)
    (hgauss : thermalPeakGaussianComparison t cut center variance e)
    (hplus : -a * u + thermalPeakOldClippedMean t cut p ((a + b) * u) -
      thermalPeakOldClippedMean t cut p 0 ≤ loss)
    (hminus : a * u + thermalPeakOldClippedMean t cut p ((a + b) * (-u)) -
      thermalPeakOldClippedMean t cut p 0 ≤ loss) :
    |thermalPeakOldReturn t cut p - b / (a + b)| ≤
      loss / (u * (a + b)) + 2 * thermalPeakGaussianDensityBound variance * ((a + b) * u) + 2 * e ∧
    |thermalPeakOldGaussianReturn (R := R) p center variance - b / (a + b)| ≤
      loss / (u * (a + b)) + 2 * thermalPeakGaussianDensityBound variance * ((a + b) * u) + 3 * e := by
  obtain ⟨hG, hT⟩ := thermalPeakOldGaussian_tests t hR cut p hp hp₁ hv (mul_pos hab hu).le hgauss
  let w (π : A × Path t) := p π.1 * probability t π.2
  let X (π : A × Path t) := thermalPeakScore t cut (-Real.log (p π.1)) π.2 / R
  have hw (π : A × Path t) : 0 ≤ w π := mul_nonneg (hp π.1) (path_probability_nonneg t hR π.2)
  have hw₁ : ∑ π, w π = 1 := by
    simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, path_probability_sum t hR, mul_one, hp₁]
  have hweight (r : ℝ) :
      (∑ π, if |X π| ≤ r then w π else 0) = thermalPeakOldTieWeight t cut p r :=
    score_product_event t p (fun j π => |thermalPeakScore t cut (-Real.log (p j)) π / R| ≤ r)
  have hreturn :
      (∑ π, if 0 ≤ X π then w π else 0) = thermalPeakOldReturn t cut p :=
    score_product_event t p (fun j π => 0 ≤ thermalPeakScore t cut (-Real.log (p j)) π / R)
  have hclip (q : ℝ) : (∑ π, w π * min (X π + q) 0) = thermalPeakOldClippedMean t cut p q :=
    score_product_sum t p (fun j π => min (thermalPeakScore t cut (-Real.log (p j)) π / R + q) 0)
  have h := score_finite_slopes w X hw hw₁ (e := loss) hu hab ((hweight _).le.trans hT)
    (by simpa only [← hclip, add_zero] using hplus)
    (by simpa only [← hclip, add_zero] using hminus)
  rw [hreturn] at h
  refine ⟨h.trans_eq (by ring), (abs_sub_le _ (thermalPeakOldReturn t cut p) _).trans ?_⟩
  rw [abs_sub_comm (thermalPeakOldGaussianReturn (R := R) p center variance)]
  exact (add_le_add hG h).trans_eq (by ring)

/-- A vanishing normalized radius has vanishing old-column tie mass. The old
alphabet, weights, and centering may all vary along the weakly convergent family. -/
theorem thermalPeakOldTieWeight_tendsto_zero
    {ι : Type*} (L : Filter ι) (scale : ι → ℝ) (hpos : ∀ i, 0 < scale i)
    (s : ι → ℕ) (t : ∀ i, Schedule F d (scale i) (s i)) (cut : ι → ℕ) (center : ι → ℝ)
    (A : ι → Type) [∀ i, Fintype (A i)] (p : ∀ i, A i → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp₁ : ∀ i, ∑ j, p i j = 1)
    {v : ℝ≥0} (hv : v ≠ 0)
    (hweak : Tendsto (fun i => thermalPeakCenteredScoreLaw (t i) (hpos i) (cut i) (center i)) L
      (𝓝 (⟨gaussianReal 0 v, inferInstance⟩ : ProbabilityMeasure ℝ)))
    (radius : ι → ℝ) (hr : ∀ᶠ i in L, 0 ≤ radius i) (hr₀ : Tendsto radius L (𝓝 0)) :
    Tendsto (fun i => thermalPeakOldTieWeight (t i) (cut i) (p i) (radius i)) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall : ∀ᶠ i in L, 2 * thermalPeakGaussianDensityBound v * radius i < ε / 2 := by
    have h := hr₀.const_mul (2 * thermalPeakGaussianDensityBound v)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hr, hsmall,
    thermalPeakGaussianComparison_eventually_of_tendsto L scale hpos s t cut center hv hweak
      (show 0 < ε / 4 by positivity)] with i hr hsmall hG
  have hnonneg : 0 ≤ thermalPeakOldTieWeight (t i) (cut i) (p i) (radius i) := by
    unfold thermalPeakOldTieWeight pathEventWeight
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp i j)
      (Finset.sum_nonneg fun π _ => by split_ifs <;>
        first | exact path_probability_nonneg (t i) (hpos i) π | exact le_rfl)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact ((thermalPeakOldGaussian_tests (t i) (hpos i) (cut i) (p i) (hp i) (hp₁ i) hv hr hG).2).trans_lt
    (by linarith only [hsmall])

set_option maxHeartbeats 700000 in
/-- On one design event, the same pair of rounded completed-period neighbors
can be used to bound the actual and Gaussian-predicted old-column-weighted
return probabilities at any eligible approximate maximizing cut. -/
theorem thermalPeakOldReturn_eventually_neighbor_slopes {d : Mesh} {F : Barrier}
    {M B lo u ε : ℝ} (hM : d.θ ≤ M) (hB : 0 < B) (hlo : 0 < lo) (hlive : lo < d.θ)
    (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {last : ℕ}, last ≤ t.slots * t.rounds → thermalPrefixDate t last ≤ t.endDate →
      ∀ {A : Type} [Fintype A], Fintype.card A ≤ D d R s₀ → ∀ (τ : Path t)
        (V : Matrix (Fin (D d R s₀)) A ℂ) (p : A → ℝ),
        Vᴴ * V = Matrix.diagonal (fun j => (p j : ℂ)) → (∑ j, p j) = 1 →
        1 - ε ≤ probabilityOf (fun z : Draw t =>
          ∀ c plus minus : ℕ, c ≤ t.rounds → plus ≤ t.rounds → minus ≤ t.rounds →
          t.slots * c ≤ last → t.slots * plus ≤ last → t.slots * minus ≤ last →
          |thermalPrefixDate t (t.slots * plus) - thermalPrefixDate t (t.slots * c) - u / R| ≤
            τ₀ d / R ^ 2 →
          |thermalPrefixDate t (t.slots * minus) - thermalPrefixDate t (t.slots * c) - (-u) / R| ≤
            τ₀ d / R ^ 2 →
          let m := t.slots * c
          let mPlus := t.slots * plus
          let mMinus := t.slots * minus
          let W := fun k => selectedHistoryColumn t z (historyScoreGridPaths t k τ) k V
          ∃ hc : 0 < ((W m)ᴴ * W m).trace.re,
          ∃ hPlus : 0 < ((W mPlus)ᴴ * W mPlus).trace.re,
          ∃ hMinus : 0 < ((W mMinus)ᴴ * W mMinus).trace.re,
          ∀ loss center error : ℝ, ∀ variance : ℝ≥0, variance ≠ 0 →
            thermalPeakGaussianComparison t m center variance error →
            thermalPeakRetainedEntropy t mPlus τ z V hPlus - thermalPeakRetainedEntropy t m τ z V hc ≤ loss →
            thermalPeakRetainedEntropy t mMinus τ z V hMinus - thermalPeakRetainedEntropy t m τ z V hc ≤ loss →
            let x := t.flow (thermalPrefixDate t m)
            let a := 2 * d.rate * x * drift d F x
            let b := production d F x
            let K := thermalPeakGaussianDensityBound variance
            |thermalPeakOldReturn t m p - b / (a + b)| ≤
              (loss / R + 3 * ε) / (u * (a + b)) + 2 * K * ((a + b) * u) + 2 * error ∧
            |thermalPeakOldGaussianReturn (R := R) p center variance - b / (a + b)| ≤
              (loss / R + 3 * ε) / (u * (a + b)) + 2 * K * ((a + b) * u) + 3 * error) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    thermalPeakEntropy_eventually_neighbor_proxy (F := F) hM hB hlo hlive hε,
    thermalPeak_eventually_neighbor_motion (F := F) hM hB hu.le hε]
    with R hR hproxy hmotion
  intro s₀ t hcap hround last hlast hdate A _ hA τ V p hV hp₁
  have hp (j : A) : 0 ≤ p j := by
    have hh := (Matrix.posSemidef_conjTranspose_mul_self V).diag_nonneg (i := j)
    simpa only [hV, Matrix.diagonal_apply_eq, Complex.ofReal_re] using (Complex.nonneg_iff.mp hh).1
  refine (hproxy t hcap hround hlast hdate hA τ V p hV hp₁).trans
    (probabilityOf_mono fun z hz c plus minus hc hplus hminus hcl hpl hml hoffPlus hoffMinus => ?_)
  let m := t.slots * c
  let mPlus := t.slots * plus
  let mMinus := t.slots * minus
  have hcd := thermalPrefixDate_mem t hR hcl hdate
  have hpd := thermalPrefixDate_mem t hR hpl hdate
  have hmd := thermalPrefixDate_mem t hR hml hdate
  obtain ⟨hS, hneighbor⟩ := hz m hcl
  obtain ⟨hSPlus, hproxyPlus⟩ := hneighbor mPlus hpl
  obtain ⟨hSMinus, hproxyMinus⟩ := hneighbor mMinus hml
  refine ⟨hS, hSPlus, hSMinus, ?_⟩
  intro loss center error variance hv hG hnPlus hnMinus x a b K
  have hx : 0 < x := d.positive.2.2.2.1.1.trans_le (t.solution.2.2.2 _ hcd).1
  have hrate := d.positive.2.2.2.2.2.1
  have hf := drift_pos (d := d) (F := F) hx
  have hb := production_pos (d := d) (F := F) hx
  have hab : 0 < a + b := by dsimp only [a, b]; positivity
  obtain ⟨hCPlus, hXPlus⟩ := hmotion t hcap hround c plus hc hplus hcd.2 hpd.2 u
    (by rw [abs_of_pos hu]) hoffPlus
  obtain ⟨hCMinus, hXMinus⟩ := hmotion t hcap hround c minus hc hminus hcd.2 hmd.2 (-u)
    (by rw [abs_neg, abs_of_pos hu]) hoffMinus
  let clip := thermalPeakOldClippedMean t m p
  have htestPlus : -a * u + clip ((a + b) * u) - clip 0 ≤ loss / R + 3 * ε := by
    have h := (abs_le.mp (hproxyPlus u)).1
    have hn := div_le_div_of_nonneg_right hnPlus hR.le
    change |(thermalPeakMeanCapacity t mPlus - thermalPeakMeanCapacity t m) / R + a * u| ≤ ε at hCPlus
    change thermalPeakScoreShiftError t m mPlus ((a + b) * u) ≤ ε at hXPlus
    change -(ε + |(thermalPeakMeanCapacity t mPlus - thermalPeakMeanCapacity t m) / R + a * u| +
      thermalPeakScoreShiftError t m mPlus ((a + b) * u)) ≤
        (thermalPeakRetainedEntropy t mPlus τ z V hSPlus - thermalPeakRetainedEntropy t m τ z V hS) / R -
          (-a * u + clip ((a + b) * u) - clip 0) at h
    linarith only [h, hn, hCPlus, hXPlus]
  have htestMinus : a * u + clip ((a + b) * (-u)) - clip 0 ≤ loss / R + 3 * ε := by
    have h := (abs_le.mp (hproxyMinus (-u))).1
    have hn := div_le_div_of_nonneg_right hnMinus hR.le
    change |(thermalPeakMeanCapacity t mMinus - thermalPeakMeanCapacity t m) / R + a * (-u)| ≤ ε at hCMinus
    change thermalPeakScoreShiftError t m mMinus ((a + b) * (-u)) ≤ ε at hXMinus
    change -(ε + |(thermalPeakMeanCapacity t mMinus - thermalPeakMeanCapacity t m) / R + a * (-u)| +
      thermalPeakScoreShiftError t m mMinus ((a + b) * (-u))) ≤
        (thermalPeakRetainedEntropy t mMinus τ z V hSMinus - thermalPeakRetainedEntropy t m τ z V hS) / R -
          (-a * (-u) + clip ((a + b) * (-u)) - clip 0) at h
    linarith only [h, hn, hCMinus, hXMinus]
  exact thermalPeakOldReturn_near_peak t hR m p hp hp₁ hv hu hab hG htestPlus htestMinus

end QG.Scalar.Records
