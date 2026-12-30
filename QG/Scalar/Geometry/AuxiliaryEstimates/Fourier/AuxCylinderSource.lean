import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderGalerkin
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceRate

/-! Continuous maps between a bounded ordinary cylindrical Fourier cutoff
and the weighted harmonic source spaces. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

local instance cylinderSourceLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem cylinder_ae_section {f g : PhaseFrequency → ℂ}
    (h : f =ᵐ[phaseFrequencyMeasure] g) (l : ℤ) :
    (fun k => f (l, k)) =ᵐ[volume] fun k => g (l, k) :=
  Measure.ae_count_iff.mp (Measure.ae_ae_eq_curry_of_prod h) l

private def cutDensity (n : ℕ) (v : CylinderL2) : ModeDensity :=
  fun l k => cylinderCut n v (l, k)

private theorem cutDensity_measurable (n : ℕ) (v : CylinderL2) (l : ℤ) :
    Measurable (cutDensity n v l) :=
  (Lp.stronglyMeasurable (cylinderCut n v)).measurable.comp (measurable_const.prodMk measurable_id)

private def cutWeightBound (m n : ℕ) : ℝ := (1 + 2 * (n : ℝ) ^ 2) ^ m

private theorem cutWeightBound_nonneg (m n : ℕ) : 0 ≤ cutWeightBound m n := by
  unfold cutWeightBound
  positivity

private theorem weightedCut_le (m n : ℕ) (v : CylinderL2) :
    ∀ᵐ p ∂phaseFrequencyMeasure, ‖cylinderWeightedMode m (cutDensity n v) p‖ ≤
      ‖cutWeightBound m n • v p‖ := by
  filter_upwards [cylinderCut_ae n v] with p hp
  have he : cutDensity n v p.1 p.2 = (cylinderCutSet n).indicator (⇑v) p := hp
  have hc := cutWeightBound_nonneg m n
  simp only [cylinderWeightedMode, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (p.1 : ℝ) ^ 2 + ‖p.2‖ ^ 2) ^ m)]
  by_cases h : p ∈ cylinderCutSet n
  · rw [indicator_of_mem h]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have h₁ : |(p.1 : ℝ)| ≤ n := h.1
    have h₂ : ‖p.2‖ ≤ n := by simpa [mem_closedBall, dist_eq_norm] using h.2
    have hl := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have hk := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rw [sq_abs] at hl
    linarith
  · rw [indicator_of_notMem h, norm_zero, mul_zero]
    positivity

private theorem weightedCut_measurable (m n : ℕ) (v : CylinderL2) :
    Measurable (cylinderWeightedMode m (cutDensity n v)) := by
  apply measurable_from_prod_countable_right
  intro l
  have h : Continuous (fun k : Space3 =>
      (((1 + (l : ℝ) ^ 2 + ‖k‖ ^ 2) ^ m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).pow _)
  exact h.measurable.mul (cutDensity_measurable n v l)

private theorem weightedCut_memLp (m n : ℕ) (v : CylinderL2) :
    MemLp (cylinderWeightedMode m (cutDensity n v)) 2 phaseFrequencyMeasure :=
  ((Lp.memLp v).const_smul (cutWeightBound m n)).mono (weightedCut_measurable m n v).aestronglyMeasurable
    (weightedCut_le m n v)

private theorem weightedCut_enorm (m n : ℕ) (v : CylinderL2) :
    eLpNorm (cylinderWeightedMode m (cutDensity n v)) 2 phaseFrequencyMeasure ≤
      ‖cutWeightBound m n‖ₑ * ‖v‖ₑ := by
  refine (eLpNorm_mono_ae (weightedCut_measurable m n v).aestronglyMeasurable
    (weightedCut_le m n v)).trans_eq ?_
  change eLpNorm (cutWeightBound m n • (⇑v : PhaseFrequency → ℂ)) 2 phaseFrequencyMeasure = _
  rw [eLpNorm_const_smul, ← Lp.enorm_def]

private theorem cutPrice_finite (s n : ℕ) (v : CylinderL2) :
    modeSourceNorm s 1 (cutDensity n v) < ∞ ∧ modeSourceNorm s 2 (cutDensity n v) < ∞ :=
  developedSource_prices_finite_of_cylinderL2 s (cutDensity_measurable n v) (weightedCut_memLp _ n v)

private theorem cutPrice_finite' (s n : ℕ) (v : CylinderL2) {p : ℝ≥0∞}
    (hp : p = 1 ∨ p = 2) : modeSourceNorm s p (cutDensity n v) < ∞ := by
  rcases hp with rfl | rfl
  · exact (cutPrice_finite s n v).1
  · exact (cutPrice_finite s n v).2

private def cutSourceLinear (s n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) :
    CylinderL2 →ₗ[ℂ] HarmonicLp p where
  toFun v := sourceOfMode (cutPrice_finite' s n v hp)
  map_add' v u := by
    apply source_eq_of_density_ae (s := s)
    intro l
    refine (sourceDensity_sourceOfMode (cutPrice_finite' s n (v + u) hp) l).trans ?_
    refine .trans ?_ (sourceDensity_add s _ _ l).symm
    have ha := cylinder_ae_section (Lp.coeFn_add (cylinderCut n v) (cylinderCut n u)) l
    filter_upwards [ha, sourceDensity_sourceOfMode (cutPrice_finite' s n v hp) l,
      sourceDensity_sourceOfMode (cutPrice_finite' s n u hp) l] with k hadd hv hu
    simpa only [Pi.add_apply, hv, hu, cutDensity, map_add] using hadd
  map_smul' a v := by
    apply source_eq_of_density_ae (s := s)
    intro l
    refine (sourceDensity_sourceOfMode (cutPrice_finite' s n (a • v) hp) l).trans ?_
    refine .trans ?_ (sourceDensity_smul s a _ l).symm
    have ha := cylinder_ae_section (Lp.coeFn_smul a (cylinderCut n v)) l
    filter_upwards [ha, sourceDensity_sourceOfMode (cutPrice_finite' s n v hp) l] with k hsmul hv
    simpa only [Pi.smul_apply, hv, cutDensity, map_smul, RingHom.id_apply, smul_eq_mul] using hsmul

private theorem cutPrice_bound :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ s n (v : CylinderL2) {p : ℝ≥0∞}, p = 1 ∨ p = 2 →
      modeSourceNorm s p (cutDensity n v) ≤ (K * ‖cutWeightBound (s + 2) n‖ₑ) * ‖v‖ₑ := by
  obtain ⟨K, hK, h⟩ := exists_developedSource_cylinderL2_constant
  refine ⟨K, hK, fun s n v p hp => ?_⟩
  have he := (h s (cutDensity_measurable n v)).trans
    (mul_le_mul' le_rfl (weightedCut_enorm (s + 2) n v))
  rw [← mul_assoc] at he
  rcases hp with rfl | rfl
  · exact (le_max_left _ _).trans he
  · exact (le_max_right _ _).trans he

/-- The unweighted cylindrical L² norm controls either source norm on
a fixed cutoff. The dependence on the cutoff is polynomial and independent
of the carrier frequency. -/
def cylinderCutToSource (s n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) :
    CylinderL2 →L[ℂ] HarmonicLp p := by
  let K := Classical.choose cutPrice_bound
  have hK := Classical.choose_spec cutPrice_bound
  refine (cutSourceLinear s n hp).mkContinuous (K.toReal * cutWeightBound (s + 2) n) fun v => ?_
  have h := hK.2 s n v hp
  rw [← enorm_sourceOfMode (cutPrice_finite' s n v hp)] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK.1.ne
    enorm_ne_top) enorm_ne_top) h
  change ‖sourceOfMode (cutPrice_finite' s n v hp)‖ ≤ K.toReal * cutWeightBound (s + 2) n * ‖v‖
  simpa only [ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs,
    abs_of_nonneg (cutWeightBound_nonneg _ _)] using h'

theorem cylinderCutToSource_density (s n : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p = 1 ∨ p = 2) (v : CylinderL2) (l : ℤ) :
    sourceDensity s (cylinderCutToSource s n hp v) l =ᵐ[volume] fun k => cylinderCut n v (l, k) := by
  change sourceDensity s (sourceOfMode (cutPrice_finite' s n v hp)) l =ᵐ[volume] cutDensity n v l
  exact sourceDensity_sourceOfMode (cutPrice_finite' s n v hp) l

/-- The two harmonic norms are carried by the same cutoff density. -/
def cylinderCutToRate (s n : ℕ) : CylinderL2 →L[ℂ] RateSource :=
  ((cylinderCutToSource s n (Or.inl rfl)).prod (cylinderCutToSource s n (Or.inr rfl))).codRestrict
    (SourceIntersection 2) (fun v => by
      intro l
      have h := (cylinderCutToSource_density s n (Or.inl rfl) v l).trans
        (cylinderCutToSource_density s n (Or.inr rfl) v l).symm
      filter_upwards [h] with k hk
      change (cylinderCutToSource s n (Or.inl rfl) v l) k =
        (cylinderCutToSource s n (Or.inr rfl) v l) k
      rw [← congrFun (weightedMode_sourceDensity s (cylinderCutToSource s n (Or.inl rfl) v) l) k,
        ← congrFun (weightedMode_sourceDensity s (cylinderCutToSource s n (Or.inr rfl) v) l) k]
      simp only [weightedMode, hk])

theorem cylinderCutToRate_density (s n : ℕ) (v : CylinderL2) (l : ℤ) :
    intersectionDensity s (cylinderCutToRate s n v) l =ᵐ[volume] fun k => cylinderCut n v (l, k) :=
  cylinderCutToSource_density s n (Or.inl rfl) v l

private theorem cylinder_ae_of_sections {f g : PhaseFrequency → ℂ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ l : ℤ, (fun k => f (l, k)) =ᵐ[volume] fun k => g (l, k)) :
    f =ᵐ[phaseFrequencyMeasure] g :=
  (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr (Measure.ae_count_iff.mpr h)

private theorem weight_one_le (s : ℕ) (l : ℤ) (k : Space3) : 1 ≤ auxModeWeight s l k := by
  unfold auxModeWeight
  have hk : 1 ≤ ScalarModel.bracket k := by
    unfold ScalarModel.bracket
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖k‖])
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (l : ℝ)])) hk

private theorem sourceMode_measurable (s : ℕ) (f : HarmonicLp 2) :
    Measurable (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) :=
  measurable_from_prod_countable_right (sourceDensity_measurable s f)

private theorem modeNorm_two_le (s : ℕ) (f : HarmonicLp 2) :
    eLpNorm (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) 2 phaseFrequencyMeasure ≤ ‖f‖ₑ := by
  let F (p : PhaseFrequency) := sourceDensity s f p.1 p.2
  let q (l : ℤ) := eLpNorm (fun k => F (l, k)) 2 volume
  have hF : Measurable F := sourceMode_measurable s f
  have hq (l : ℤ) : q l ≤ eLpNorm (weightedMode s (sourceDensity s f) l) 2 volume := by
    apply eLpNorm_mono (sourceDensity_measurable s f l).aestronglyMeasurable
    intro k
    rw [norm_weightedMode]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_one_le s l k)
  have hsum : (∑' l, q l) ≤ ‖f‖ₑ := by
    rw [← modeSourceNorm_sourceDensity s f]
    exact ENNReal.tsum_le_tsum hq
  have hsq {X : Type} [MeasurableSpace X] (μ : Measure X) {u : X → ℂ}
      (hu : AEStronglyMeasurable u μ) :
      (∫⁻ x, ‖u x‖ₑ ^ (2 : ℕ) ∂μ) = eLpNorm u 2 μ ^ (2 : ℕ) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] using h.symm
  rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ)), ENNReal.rpow_two, ENNReal.rpow_two]
  change eLpNorm F 2 phaseFrequencyMeasure ^ (2 : ℕ) ≤ _
  rw [← hsq phaseFrequencyMeasure (u := F) hF.aestronglyMeasurable,
    phaseFrequencyMeasure, lintegral_prod _ (hF.enorm.pow_const 2).aemeasurable, lintegral_count]
  calc
    _ = ∑' l, q l ^ (2 : ℕ) := by
      apply tsum_congr
      intro l
      exact hsq volume (sourceDensity_measurable s f l).aestronglyMeasurable
    _ ≤ ∑' l, ‖f‖ₑ * q l := by
      apply ENNReal.tsum_le_tsum
      intro l
      rw [pow_two]
      exact mul_le_mul' ((ENNReal.le_tsum l).trans hsum) le_rfl
    _ ≤ ‖f‖ₑ ^ (2 : ℕ) := by
      rw [ENNReal.tsum_mul_left, pow_two]
      exact mul_le_mul' le_rfl hsum

private theorem sourceMode_memLp (s : ℕ) (f : HarmonicLp 2) :
    MemLp (fun p : PhaseFrequency => sourceDensity s f p.1 p.2) 2 phaseFrequencyMeasure :=
  memLp_iff.mpr ((modeNorm_two_le s f).trans_lt enorm_lt_top)

private def sourceToCylinderLinear (s : ℕ) : HarmonicLp 2 →ₗ[ℂ] CylinderL2 where
  toFun f := (sourceMode_memLp s f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(sourceMode_memLp s (f + g)).coeFn_toLp, (sourceMode_memLp s f).coeFn_toLp,
      (sourceMode_memLp s g).coeFn_toLp,
      Lp.coeFn_add ((sourceMode_memLp s f).toLp _) ((sourceMode_memLp s g).toLp _),
      cylinder_ae_of_sections (sourceMode_measurable s (f + g))
        ((sourceMode_measurable s f).add (sourceMode_measurable s g)) (sourceDensity_add s f g)]
      with p ha hf hg hadd hs
    simpa only [ha, hf, hg, hadd, Pi.add_apply] using hs
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(sourceMode_memLp s (a • f)).coeFn_toLp, (sourceMode_memLp s f).coeFn_toLp,
      Lp.coeFn_smul a ((sourceMode_memLp s f).toLp _),
      cylinder_ae_of_sections (sourceMode_measurable s (a • f))
        ((sourceMode_measurable s f).const_smul a) (sourceDensity_smul s a f)]
      with p ha hf hsmul hs
    simpa only [ha, hf, hsmul, Pi.smul_apply, RingHom.id_apply] using hs

/-- Sum the unweighted harmonic L² densities into the cylindrical L² space.
The operator norm is at most one, independently of the price order. -/
def sourceToCylinder (s : ℕ) : HarmonicLp 2 →L[ℂ] CylinderL2 :=
  (sourceToCylinderLinear s).mkContinuous 1 fun f => by
    change ‖(sourceMode_memLp s f).toLp _‖ ≤ _
    rw [one_mul, ← toReal_enorm (x := (sourceMode_memLp s f).toLp _), Lp.enorm_toLp]
    exact ENNReal.toReal_mono enorm_ne_top (modeNorm_two_le s f)

theorem sourceToCylinder_ae (s : ℕ) (f : HarmonicLp 2) :
    ⇑(sourceToCylinder s f) =ᵐ[phaseFrequencyMeasure] fun p => sourceDensity s f p.1 p.2 :=
  (sourceMode_memLp s f).coeFn_toLp

theorem cylinderCut_sourceToCylinder_ae (s n : ℕ) (f : HarmonicLp 2) :
    ⇑(cylinderCut n (sourceToCylinder s f)) =ᵐ[phaseFrequencyMeasure]
      (cylinderCutSet n).indicator (fun p => sourceDensity s f p.1 p.2) := by
  filter_upwards [cylinderCut_ae n (sourceToCylinder s f), sourceToCylinder_ae s f] with p hp hq
  by_cases h : p ∈ cylinderCutSet n <;> simp [hp, hq, h]

end QG.Scalar.Geometry.AuxiliaryPrice
