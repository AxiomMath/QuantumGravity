import QG.Scalar.Scattering.PhaseSpace.Coarea

noncomputable section
open Filter MeasureTheory Measure Set
open scoped ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem delta_product_bound {K : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsAddHaarMeasure]
    (g : Four × K → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Four) (ε : ℝ), 0 < ε →
      (∫ z, g z * deltaApprox ε (z.1 - q) ∂((volume : Measure Four).prod ν)) ≤ C := by
  let ν₄ : Measure Four := volume
  let τ : Measure (Four × K) := ν₄.prod ν
  have hν₄ : ν₄.IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)
  let S := Prod.snd '' tsupport g
  have hS : IsCompact S := hs.image continuous_snd
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hg
  let M₀ := max M 0
  refine ⟨M₀ * ν.real S, mul_nonneg (le_max_right M 0) measureReal_nonneg, ?_⟩
  intro q ε hε
  let B := Metric.ball q ε
  let a := ν₄.real (Metric.ball (0 : Four) ε)
  have ha : 0 < a :=
    ENNReal.toReal_pos (Metric.measure_ball_pos ν₄ 0 hε).ne' measure_ball_lt_top.ne
  have hmeas : MeasurableSet (B ×ˢ S) :=
    Metric.isOpen_ball.measurableSet.prod hS.isClosed.measurableSet
  have hfinite : τ (B ×ˢ S) < ∞ := by
    rw [prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top hS.measure_lt_top
  have hvolume : τ.real (B ×ˢ S) = a * ν.real S := by
    rw [measureReal_def, prod_prod, ENNReal.toReal_mul]
    exact congrArg (· * ν.real S) (addHaar_real_ball_center ν₄ q ε)
  have hzero (z : Four × K) (hz : z.2 ∉ S) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz ⟨z, h, rfl⟩
  have hweight : (fun z => g z * deltaApprox ε (z.1 - q)) =
      (B ×ˢ S).indicator (fun z => g z * a⁻¹) := by
    funext z
    have hball : z.1 ∈ B ↔ ‖z.1 - q‖ < ε := by
      change dist z.1 q < ε ↔ _
      rw [dist_eq_norm]
    by_cases hz : z.1 ∈ B
    · rw [deltaApprox, ite_eq_left (hball.mp hz)]
      by_cases hs' : z.2 ∈ S
      · rw [indicator_of_mem (show z ∈ B ×ˢ S from ⟨hz, hs'⟩)]
      · rw [indicator_of_notMem (show z ∉ B ×ˢ S from fun h => hs' h.2), hzero z hs', zero_mul]
    · rw [deltaApprox, ite_eq_right (fun h => hz (hball.mpr h)), mul_zero,
        indicator_of_notMem (show z ∉ B ×ˢ S from fun h => hz h.1)]
  change (∫ z, g z * deltaApprox ε (z.1 - q) ∂τ) ≤ M₀ * ν.real S
  rw [hweight, integral_indicator hmeas, integral_mul_const]
  calc
    _ ≤ ‖∫ z in B ×ˢ S, g z ∂τ‖ * a⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.mpr ha.le)
    _ ≤ (M₀ * τ.real (B ×ˢ S)) * a⁻¹ :=
      mul_le_mul_of_nonneg_right
        (norm_setIntegral_le_of_norm_le_const hfinite fun z _ => (hM z).trans (le_max_left M 0))
        (inv_nonneg.mpr ha.le)
    _ = M₀ * ν.real S := by
      rw [hvolume]
      calc
        _ = M₀ * ν.real S * (a * a⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ ha.ne', mul_one]

/-- A split linear projection has a uniform bound on its translated ball
averages against a continuous compactly supported test. -/
theorem delta_linear_bound {K E : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E ≃L[ℝ] Four × K)
    (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Four) (ε : ℝ), 0 < ε →
      (∫ y, g y * deltaApprox ε ((L y).1 - q) ∂μ) ≤ C := by
  let ν : Measure K := addHaar
  let τ : Measure (Four × K) := (volume : Measure Four).prod ν
  have hν : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := K)).IsAddHaarMeasure
  have hvol : (volume : Measure Four).IsAddHaarMeasure :=
    prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Space3)
  have hτ : τ.IsAddHaarMeasure := prod.instIsAddHaarMeasure (volume : Measure Four) ν
  have hmap : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor (μ.map L) τ
  have hμ : μ.map L = c • τ := isAddLeftInvariant_eq_smul _ _
  let f : Four × K → ℝ := g ∘ L.symm
  have hf : Continuous f := hg.comp L.symm.continuous
  have hfs : HasCompactSupport f := hs.comp_homeomorph L.symm.toHomeomorph
  obtain ⟨C, hC, hbound⟩ := delta_product_bound ν f hf hfs
  refine ⟨(c : ℝ) * C, mul_nonneg c.coe_nonneg hC, fun q ε hε => ?_⟩
  calc
    _ = ∫ z, f z * deltaApprox ε (z.1 - q) ∂μ.map L := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph, f, Function.comp_apply,
        L.symm_apply_apply] using
        (L.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
          (fun z => f z * deltaApprox ε (z.1 - q))).symm
    _ = (c : ℝ) * ∫ z, f z * deltaApprox ε (z.1 - q) ∂τ := by
      rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hbound q ε hε) c.coe_nonneg

/-- Continuous compactly supported tests admit a uniform bound over all
target centres and positive radii when the map is regular on the support. -/
theorem delta_uniform_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → Four) (hf : Continuous f)
    (g : E → ℝ) (hg : Continuous g) (hs : HasCompactSupport g)
    (hr : ∀ x ∈ tsupport g, ContDiffAt ℝ 1 f x ∧ Function.Surjective (fderiv ℝ f x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Four) (ε : ℝ), 0 < ε →
      (∫ y, g y * deltaApprox ε (f y - q) ∂μ) ≤ C := by
  let P (G : E → ℝ) := Continuous G ∧ HasCompactSupport G ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Four) (ε : ℝ), 0 < ε →
      (∫ y, G y * deltaApprox ε (f y - q) ∂μ) ≤ C
  have hz : P 0 := ⟨continuous_zero, HasCompactSupport.zero, 0, le_rfl, by simp⟩
  have ha : ∀ F G, P F → P G → P (F + G) := by
    rintro F G ⟨hF, hsF, C, hC, hbF⟩ ⟨hG, hsG, D, hD, hbG⟩
    refine ⟨hF.add hG, hsF.add hsG, C + D, add_nonneg hC hD, fun q ε hε => ?_⟩
    have hfq : Continuous (fun y => f y - q) := hf.sub continuous_const
    simp only [Pi.add_apply, add_mul, integral_add (delta_integrable μ hfq hF hsF ε)
      (delta_integrable μ hfq hG hsG ε)]
    exact add_le_add (hbF q ε hε) (hbG q ε hε)
  suffices P g from this.2.2
  apply compact_test_induction P hz ha g hg hs
  intro x hx
  obtain ⟨L, e, he₀, hL, he, _⟩ := conservation_chart f x (hr x hx).1 (hr x hx).2
  refine ⟨e.target, e.open_target.mem_nhds he₀, fun G hG hsG ht => ?_⟩
  obtain ⟨hG', hsG'⟩ := chartDensity_regular e he G hG hsG ht
  obtain ⟨C, hC, hbound⟩ := delta_linear_bound μ L _ hG' hsG'
  refine ⟨hG, hsG, C, hC, fun q ε hε => ?_⟩
  rw [chartDensity_integral μ e he G ht (fun y => f y - q) (fun y => (L y).1 - q)
    (fun y hy => congrArg (· - q) (hL y hy)) ε]
  exact hbound q ε hε

end QG.Scalar.Scattering
