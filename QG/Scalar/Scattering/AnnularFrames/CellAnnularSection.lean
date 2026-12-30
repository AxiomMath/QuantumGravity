import QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile
import Mathlib.MeasureTheory.Function.L2Space

/-! Disjoint-support sums in the weighted velocity space. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable (W : AnnularProfile)

theorem wave_unique {u : Space3} {i j : ℕ} (hi : W.wave i u ≠ 0)
    (hj : W.wave j u ≠ 0) : i = j :=
  by_contra fun h => Set.disjoint_left.mp (W.disjoint h) (W.support i u hi) (W.support j u hj)

/-- A velocity section with coefficient vectors in a real normed space. At each
velocity there is at most one contributing index. -/
def sectionValue {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (u : Space3) : G :=
  ∑' i, W.wave i u • a i

theorem sectionValue_at {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) {u : Space3} {i : ℕ} (hi : W.wave i u ≠ 0) :
    sectionValue W a u = W.wave i u • a i :=
  tsum_eq_single i fun j hji => by
    rw [show W.wave j u = 0 from by
      by_contra hj
      exact hji (wave_unique W hj hi), zero_smul]

theorem sectionValue_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) {u : Space3} (hu : ∀ i, W.wave i u = 0) :
    sectionValue W a u = 0 := by
  simp [sectionValue, hu]

theorem sectionValue_hasSum {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (u : Space3) : HasSum (fun i => W.wave i u • a i) (sectionValue W a u) := by
  by_cases h : ∃ i, W.wave i u ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [sectionValue_at W a hi]
    apply hasSum_single i
    intro j hji
    rw [show W.wave j u = 0 from by
      by_contra hj
      exact hji (wave_unique W hj hi), zero_smul]
  · push Not at h
    simp [sectionValue, h]

private theorem sectionValue_aestronglyMeasurable {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (a : ℕ → G) :
    AEStronglyMeasurable (sectionValue W a) velocityMeasure := by
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N u => ∑ i ∈ Finset.range N, W.wave i u • a i)
  · intro N
    exact (Finset.range N).aestronglyMeasurable_fun_sum fun i _ =>
      (W.regular i).aestronglyMeasurable.smul aestronglyMeasurable_const
  · exact Eventually.of_forall fun u => (sectionValue_hasSum W a u).tendsto_sum_nat

private theorem sectionValue_normSq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (u : Space3) :
    ‖sectionValue W a u‖ ^ 2 = ∑' i, (W.wave i u)^2 * ‖a i‖^2 := by
  by_cases h : ∃ i, W.wave i u ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [sectionValue_at W a hi, tsum_eq_single i, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    intro j hji
    rw [show W.wave j u = 0 from by
      by_contra hj
      exact hji (wave_unique W hj hi)]
    simp
  · push Not at h
    simp [sectionValue_zero W a h, h]

private theorem sectionValue_normSq_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (ha : Summable fun i => ‖a i‖^2) :
    Integrable (fun u => ‖sectionValue W a u‖ ^ 2) velocityMeasure ∧
      (∫ u, ‖sectionValue W a u‖ ^ 2 ∂velocityMeasure) = ∑' i, ‖a i‖^2 := by
  let r (i : ℕ) (u : Space3) : ℝ := (W.wave i u)^2 * ‖a i‖^2
  have hnon (i : ℕ) (u : Space3) : 0 ≤ r i u := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hint (i : ℕ) : Integrable (r i) velocityMeasure := by
    have h := (memLp_two_iff_integrable_sq_norm (W.regular i).aestronglyMeasurable).mp (W.regular i)
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h.mul_const _
  have hval (i : ℕ) : (∫ u, r i u ∂velocityMeasure) = ‖a i‖^2 := by
    simp [r, integral_mul_const, W.unit]
  have hsum (u : Space3) : Summable (fun i => r i u) := by
    by_cases h : ∃ i, W.wave i u ≠ 0
    · obtain ⟨i, hi⟩ := h
      apply (hasSum_single i (f := fun i => r i u) fun j hji => ?_).summable
      have hj : W.wave j u = 0 := by
        by_contra hj
        exact hji (wave_unique W hj hi)
      simp [r, hj]
    · push Not at h
      simp [r, h]
  have hlin (i : ℕ) : (∫⁻ u, ENNReal.ofReal (r i u) ∂velocityMeasure) =
      ENNReal.ofReal (‖a i‖^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint i) (Eventually.of_forall (hnon i)), hval]
  have htotal :
      (∫⁻ u, ENNReal.ofReal (‖sectionValue W a u‖ ^ 2) ∂velocityMeasure) =
        ENNReal.ofReal (∑' i, ‖a i‖^2) := by
    have hpoint (u : Space3) :
        ENNReal.ofReal (‖sectionValue W a u‖ ^ 2) = ∑' i, ENNReal.ofReal (r i u) := by
      rw [sectionValue_normSq W a]
      exact ENNReal.ofReal_tsum_of_nonneg (fun i => hnon i u) (hsum u)
    simp_rw [hpoint]
    rw [lintegral_tsum (f := fun i u => ENNReal.ofReal (r i u))
      (fun i => ENNReal.measurable_ofReal.comp_aemeasurable (hint i).aemeasurable)]
    simp_rw [hlin, ← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg ‖a i‖) ha]
  have hI : Integrable (fun u => ‖sectionValue W a u‖ ^ 2) velocityMeasure := by
    refine ⟨(sectionValue_aestronglyMeasurable W a).norm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun u => sq_nonneg _), htotal]
    exact ENNReal.ofReal_lt_top
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun u => sq_nonneg _)] at htotal
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun _ => sq_nonneg _))
    (tsum_nonneg (fun _ => sq_nonneg _))).mp htotal

theorem sectionValue_memLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (ha : Summable fun i => ‖a i‖^2) :
    MemLp (sectionValue W a) 2 velocityMeasure :=
  (memLp_two_iff_integrable_sq_norm (sectionValue_aestronglyMeasurable W a)).mpr
    (sectionValue_normSq_integral W a ha).1

/-- Assemble square-summable coefficient vectors into the weighted velocity L² space. -/
def sectionLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (ha : Summable fun i => ‖a i‖^2) : Lp G 2 velocityMeasure :=
  (sectionValue_memLp W a ha).toLp _

theorem sectionLp_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℕ → G) (ha : Summable fun i => ‖a i‖^2) :
    ⇑(sectionLp W a ha) =ᵐ[velocityMeasure] sectionValue W a :=
  MemLp.coeFn_toLp _

theorem sectionLp_normSq {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a : ℕ → G) (ha : Summable fun i => ‖a i‖^2) :
    ‖sectionLp W a ha‖^2 = ∑' i, ‖a i‖^2 := by
  calc
    _ = ∫ u, ‖sectionLp W a ha u‖^2 ∂velocityMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
    _ = ∫ u, ‖sectionValue W a u‖^2 ∂velocityMeasure :=
      integral_congr_ae ((sectionLp_ae W a ha).mono fun _ h =>
        congrArg (fun v : G => ‖v‖^2) h)
    _ = _ := (sectionValue_normSq_integral W a ha).2

/-- The energy coefficient of an active dyadic layer. -/
def coefficient (E : ℝ) (i : ℕ) : ℝ :=
  if W.firstLayer ≤ i then W.χ (E / (2 : ℝ)^i) else 0

theorem atEnergy_eq_sectionValue (E : ℝ) (u : Space3) :
    W.atEnergy E u = sectionValue W (coefficient W E) u := by
  unfold AnnularProfile.atEnergy sectionValue
  congr 1
  funext i
  by_cases hi : W.firstLayer ≤ i
  · simp [coefficient, hi, smul_eq_mul, mul_comm]
  · simp [coefficient, hi]

/-- Joint measurability holds for every literal profile, even when its annular
waves are supplied as almost-everywhere measurable representatives. -/
theorem atEnergy_aestronglyMeasurable (μ : Measure ℝ) [SFinite μ] :
    AEStronglyMeasurable (fun z : ℝ × Space3 => W.atEnergy z.1 z.2)
      (μ.prod velocityMeasure) := by
  let : SFinite velocityMeasure := by unfold velocityMeasure; infer_instance
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N z => ∑ i ∈ Finset.range N, W.wave i z.2 * coefficient W z.1 i)
  · intro N
    let term (i : ℕ) (z : ℝ × Space3) := W.wave i z.2 * coefficient W z.1 i
    have hterm (i : ℕ) : AEStronglyMeasurable (term i) (μ.prod velocityMeasure) := by
      have hχ : Continuous (fun t : ℝ => coefficient W t i) := by
        by_cases hi : W.firstLayer ≤ i
        · simp only [coefficient, ite_eq_left hi]
          exact (W.smooth 0).continuous.comp (continuous_id.div_const ((2 : ℝ)^i))
        · simp [coefficient, hi, continuous_const]
      have hwave := (W.regular i).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := velocityMeasure))
      exact hwave.mul (hχ.comp continuous_fst).aestronglyMeasurable
    exact (Finset.range N).aestronglyMeasurable_fun_sum (f := term) fun i _ => hterm i
  · exact Eventually.of_forall fun z => by
      rw [atEnergy_eq_sectionValue]
      simpa only [smul_eq_mul] using
        (sectionValue_hasSum W (coefficient W z.1) z.2).tendsto_sum_nat

theorem weightBorel_of_bound (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C) (m : ℝ) (u : Space3) :
    IsBoundedBorel (fun e => (W.atEnergy (e / m) u : ℂ)) := by
  by_cases h : ∃ i, W.wave i u ≠ 0
  · obtain ⟨i, hi⟩ := h
    by_cases hn : W.firstLayer ≤ i
    · have hform (e : ℝ) :
          W.atEnergy (e / m) u = W.wave i u * W.χ (e / m / (2 : ℝ)^i) := by
        rw [atEnergy_eq_sectionValue, sectionValue_at W _ hi]
        simp [coefficient, hn, smul_eq_mul]
      simp_rw [hform]
      refine ⟨(Complex.continuous_ofReal.comp (continuous_const.mul
        ((W.smooth 0).continuous.comp ((continuous_id.div_const _).div_const _)))).measurable,
        |W.wave i u| * C, fun e => ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    · have hzero (e : ℝ) : W.atEnergy (e / m) u = 0 := by
        rw [atEnergy_eq_sectionValue, sectionValue_at W _ hi]
        simp [coefficient, hn]
      simp_rw [hzero, Complex.ofReal_zero]
      exact ⟨measurable_const, 0, fun _ => by simp⟩
  · push Not at h
    simp_rw [atEnergy_eq_sectionValue, sectionValue_zero W _ h, Complex.ofReal_zero]
    exact ⟨measurable_const, 0, fun _ => by simp⟩

theorem physical_weightBorel (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (m : ℝ) (u : Space3) :
    IsBoundedBorel (fun e => ((profile first hfirst ε hε).atEnergy (e / m) u : ℂ)) :=
  weightBorel_of_bound _ 1 chi_abs_le_one m u

theorem physical_coefficient_hasSum (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (E : ℝ) :
    Summable (fun i => ‖coefficient (profile first hfirst ε hε) E i‖^2) := by
  simp only [coefficient, profile, Real.norm_eq_abs, sq_abs]
  exact (dyadic_hasSum first E).summable

/-- The scalar section as an actual vector in the weighted velocity L² space. -/
def energySection (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (E : ℝ) : Lp ℝ 2 velocityMeasure :=
  sectionLp (profile first hfirst ε hε) _ (physical_coefficient_hasSum first hfirst ε hε E)

theorem energySection_ae (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (E : ℝ) :
    ⇑(energySection first hfirst ε hε E) =ᵐ[velocityMeasure]
      (profile first hfirst ε hε).atEnergy E :=
  (sectionLp_ae (profile first hfirst ε hε) _ _).trans
    (Eventually.of_forall fun u => (atEnergy_eq_sectionValue _ E u).symm)

theorem energySection_norm_le_one (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (E : ℝ) :
    ‖energySection first hfirst ε hε E‖ ≤ 1 := by
  have h : ‖energySection first hfirst ε hε E‖^2 ≤ 1 := by
    rw [energySection, sectionLp_normSq]
    simpa only [coefficient, profile, Real.norm_eq_abs, sq_abs] using dyadic_squares_le_one first E
  nlinarith [norm_nonneg (energySection first hfirst ε hε E)]

theorem energySection_norm (first : ℕ) (hfirst : 0 < first) (ε : ℕ → ℝ)
    (hε : ∀ i, 0 < ε i) (E : ℝ) (hE : (2 : ℝ)^(first+1) ≤ E) :
    ‖energySection first hfirst ε hε E‖ = 1 := by
  have h : ‖energySection first hfirst ε hε E‖^2 = 1 := by
    rw [energySection, sectionLp_normSq]
    simpa only [coefficient, profile, Real.norm_eq_abs, sq_abs] using dyadic_squares first E hE
  nlinarith [norm_nonneg (energySection first hfirst ε hε E)]

end QG.Scalar.Scattering.AnnularFrame
