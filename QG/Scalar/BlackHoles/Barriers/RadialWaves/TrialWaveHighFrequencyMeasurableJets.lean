import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Frequency measurability of the genuine observation derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace QG.Scalar.Barriers

private theorem measurable_fderiv_apply_of_sections {K E G : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {U : Set E} (hU : IsOpen U) {F : K → E → G}
    (hF : ∀ p ∈ U, Measurable (fun k => F k p))
    (hd : ∀ k p, p ∈ U → DifferentiableAt ℝ (F k) p) {p : E} (hp : p ∈ U) (v : E) :
    Measurable (fun k => fderiv ℝ (F k) p v) := by
  classical
  let t (n : ℕ) := ((n : ℝ)+1)⁻¹
  have ht : Tendsto t atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have ht₀ : Tendsto t atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun n => ?_⟩
    exact (show 0 < t n by dsimp [t]; positivity).ne'
  let q (n : ℕ) := p+t n • v
  have hq : Tendsto q atTop (𝓝 p) := by
    simpa only [q,zero_smul,add_zero] using tendsto_const_nhds.add (ht.smul_const v)
  let A (n : ℕ) (k : K) := if q n ∈ U then (t n)⁻¹ • (F k (q n)-F k p) else 0
  have hA (n : ℕ) : Measurable (A n) := by
    by_cases hn : q n ∈ U
    · change Measurable (fun k => if q n ∈ U then (t n)⁻¹ • (F k (q n)-F k p) else 0)
      simp only [ite_eq_left hn]
      exact ((hF (q n) hn).sub (hF p hp)).const_smul (t n)⁻¹
    · have hz : Measurable (fun _ : K => (0:G)) := measurable_const
      simpa only [A,ite_eq_right hn] using hz
  apply measurable_of_tendsto_metrizable hA
  rw [tendsto_pi_nhds]
  intro k
  have hline : HasDerivAt (fun u : ℝ => F k (p+u • v)) (fderiv ℝ (F k) p v) 0 := by
    have hpath : HasDerivAt (fun u : ℝ => p+u • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
    simpa only [Function.comp_def] using
      ((hd k p hp).hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp))
  have hh := hline.tendsto_slope_zero.comp ht₀
  refine hh.congr' ?_
  filter_upwards [hq.eventually (hU.mem_nhds hp)] with n hn
  have hn' : p + t n • v ∈ U := hn
  simp only [A,Function.comp_def,zero_add,zero_smul,add_zero,q,ite_eq_left hn']

/-- In finite observation dimension, measurability of the values on an
open patch implies measurability of the Fréchet derivative for a family
differentiable in the observation point. -/
theorem trialWave_measurable_fderiv_of_sections {K E G : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {U : Set E} (hU : IsOpen U) {F : K → E → G}
    (hF : ∀ p ∈ U, Measurable (fun k => F k p))
    (hd : ∀ k p, p ∈ U → DifferentiableAt ℝ (F k) p) {p : E} (hp : p ∈ U) :
    Measurable (fun k => fderiv ℝ (F k) p) := by
  let b := Module.finBasis ℝ E
  let c (i : Fin (Module.finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let D (k : K) := fderiv ℝ (F k) p
  have he (k : K) : D k = ∑ i, (c i).smulRight (D k (b i)) := by
    ext v
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply,c,
      LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply]
    simp_rw [← map_smul]
    rw [← map_sum,b.sum_repr]
  change Measurable D
  rw [show D = _ from funext he]
  apply Finset.measurable_sum
  intro i _
  have hz : Measurable (fun k => D k (b i)) :=
    measurable_fderiv_apply_of_sections hU hF hd hp (b i)
  exact ((ContinuousLinearMap.smulRightL ℝ E G (c i)).continuous.measurable).comp hz

/-- Both observation derivatives are frequency measurable on the same
patch as the mode values. -/
theorem trialWave_measurable_two_jets_of_sections {K E G : Type*} [MeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {U : Set E} (hU : IsOpen U) {F : K → E → G}
    (hF : ∀ p ∈ U, Measurable (fun k => F k p))
    (hd : ∀ k, ContDiffOn ℝ 2 (F k) U) {p : E} (hp : p ∈ U) :
    Measurable (fun k => fderiv ℝ (F k) p) ∧
      Measurable (fun k => fderiv ℝ (fderiv ℝ (F k)) p) := by
  have h₁ (q : E) (hq : q ∈ U) : Measurable (fun k => fderiv ℝ (F k) q) :=
    trialWave_measurable_fderiv_of_sections hU hF
      (fun k r hr => ((hd k).contDiffAt (hU.mem_nhds hr)).differentiableAt (by decide)) hq
  refine ⟨h₁ p hp,trialWave_measurable_fderiv_of_sections hU h₁ (fun k q hq => ?_) hp⟩
  exact (((hd k).contDiffAt (hU.mem_nhds hq)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)

/-- Joint continuity on a measurable frequency band supplies the
measurability hypotheses for differentiating its covariance integral.
The derivatives are those of the actual mode on the observation patch. -/
theorem trialWave_aestronglyMeasurable_two_jets {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G]
    {U : Set E} (hU : IsOpen U) {S : Set ℝ} (hS : MeasurableSet S)
    {μ : Measure ℝ} {F : ℝ → E → G} (hF : ContinuousOn (Function.uncurry F) (S ×ˢ U))
    (hd : ∀ k ∈ S, ContDiffOn ℝ 2 (F k) U) {p : E} (hp : p ∈ U) :
    AEStronglyMeasurable (fun k => F k p) (μ.restrict S) ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (F k) p) (μ.restrict S) ∧
      AEStronglyMeasurable (fun k => fderiv ℝ (fderiv ℝ (F k)) p) (μ.restrict S) := by
  let G' (k : S) := F k.val
  have hm (q : E) (hq : q ∈ U) : Measurable (fun k : S => G' k q) := by
    have hc : Continuous (fun k : S => G' k q) := continuousOn_univ.mp
      (hF.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
        (fun k _ => ⟨k.property,hq⟩))
    exact hc.measurable
  obtain ⟨h₁,h₂⟩ := trialWave_measurable_two_jets_of_sections hU hm
    (fun k : S => hd k.val k.property) hp
  exact ⟨(aemeasurable_restrict_of_measurable_subtype hS (hm p hp)).aestronglyMeasurable,
    (aemeasurable_restrict_of_measurable_subtype hS h₁).aestronglyMeasurable,
    (aemeasurable_restrict_of_measurable_subtype hS h₂).aestronglyMeasurable⟩

end QG.Scalar.Barriers
