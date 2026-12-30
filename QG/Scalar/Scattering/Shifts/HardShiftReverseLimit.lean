import QG.Scalar.Scattering.Shifts.HardShiftReverseFourier
import QG.Scalar.Scattering.Shifts.HardShiftReverseMeasurable
import QG.Scalar.Scattering.Shifts.HardShiftReverseBoxes

/-! Square domination and convergence for the raw reverse row. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_mass_pos from QG.Scalar.Scattering.Shifts.HardShiftWindow
open private hardShift_cis_norm from QG.Scalar.Scattering.Shifts.HardShiftFreeSample

local instance reverseLimitPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local instance reverseLimitLegSFinite : SFinite occupationLegMeasure := by
  unfold occupationLegMeasure
  infer_instance

local instance reverseLimitSampleSFinite : SFinite sampleMeasure := by
  unfold sampleMeasure
  infer_instance

local instance reverseLimitFibreSFinite : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

def hardShiftReverseAmplitude (c : Constants) (B D : ℝ) (v : Space3)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (o : HardShiftOutgoingFibre) (z : Sample) : ℂ :=
  (hardShiftReverseCoeff c B D v i a s o z : ℂ) *
    w (hardShiftOutputMap (hardShiftToOutput v o)) a

theorem hardShiftReverseRow_norm_le (c : Constants) (B D t : ℝ) (v : Space3)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) (w : Sector 3) (z : Sample) :
    ‖hardShiftReverseRow c B D t v i a s w z‖ ≤
      ∫ o, ‖hardShiftReverseAmplitude c B D v i a s w o z‖ ∂hardShiftOutgoingFibreMeasure := by
  unfold hardShiftReverseRow
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun o => by
    dsimp only
    rw [mul_assoc, norm_mul, Complex.norm_conj, hardShift_cis_norm, one_mul, hardShiftReverseAmplitude]

theorem hardShiftReverseRow_sq_tendsto_of_dominated (c : Constants) (B D : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} (hw : Measurable (fun k => w k a))
    {G : Space3 × Sample → ℝ≥0∞}
    (hG : (∫⁻ y, G y ∂(volume : Measure Space3).prod sampleMeasure) < ⊤)
    (hdom : ∀ᵐ y : Space3 × Sample ∂(volume : Measure Space3).prod sampleMeasure,
      Integrable (fun o => hardShiftReverseAmplitude c B D y.1 i a s w o y.2) hardShiftOutgoingFibreMeasure ∧
      ENNReal.ofReal ((∫ o, ‖hardShiftReverseAmplitude c B D y.1 i a s w o y.2‖
        ∂hardShiftOutgoingFibreMeasure)^2) ≤ G y) :
    Tendsto (fun t => ∫⁻ y : Space3 × Sample,
      ENNReal.ofReal (‖hardShiftReverseRow c B D t y.1 i a s w y.2‖^2)
      ∂(volume : Measure Space3).prod sampleMeasure) (cocompact ℝ) (𝓝 0) := by
  let : (cocompact ℝ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have ht := tendsto_lintegral_filter_of_dominated_convergence
    (μ := (volume : Measure Space3).prod sampleMeasure)
    (l := cocompact ℝ) (f := fun _ => 0) G
    (F := fun t y => ENNReal.ofReal (‖hardShiftReverseRow c B D t y.1 i a s w y.2‖^2))
    (Eventually.of_forall fun t =>
      ((measurable_hardShiftReverseRow c B D t i a s hw).norm.pow_const 2).ennreal_ofReal)
    (Eventually.of_forall fun t => hdom.mono fun y hy =>
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (hardShiftReverseRow_norm_le c B D t y.1 i a s w y.2) 2)).trans hy.2)
    hG.ne
  rw [lintegral_zero] at ht
  apply ht
  filter_upwards [hdom] with y hy
  have h := (hardShiftReverseRow_tendsto_pointwise c B D y.1 i a s w y.2 hy.1).norm.pow 2
  simpa only [Function.comp_def, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h

attribute [local irreducible] hardShiftReverseCoeff hardShiftOutputMap hardShiftToOutput in
theorem hardShiftReverseAmplitude_support (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε)
    {i : Fin 2} {a : Spins 3} {s : Spins 2} {w : Sector 3}
    (hwlo : ∀ k, energy k < ε → w k a = 0)
    {v : Space3} {o : HardShiftOutgoingFibre} {z : Sample}
    (hn : hardShiftReverseAmplitude c B D v i a s w o z ≠ 0) :
    ε ≤ o.1 ∧ o ∈ hardShiftReverseOutgoingBox ε (ε*(ε/c.mass)^6) D ∧
      (v,z) ∈ hardShiftReverseIncomingBox D := by
  have hc : hardShiftReverseCoeff c B D v i a s o z ≠ 0 := by
    intro h
    simp [hardShiftReverseAmplitude,h] at hn
  have hg : hardShiftToOutput v o ∈ hardShiftOutputDomain := by
    by_contra hh
    apply hc
    unfold hardShiftReverseCoeff
    exact ite_eq_right fun h => hh h.1
  have hE : energy (hardShiftOutputMap (hardShiftToOutput v o)) = o.1 := by
    simpa only [energy, hardShiftOutputMap, hardShiftToOutput] using
      congrArg Prod.fst (hardShiftTriple_total hg.1 hg.2 o.2.2)
  have he : ε ≤ o.1 := by
    by_contra! he
    simp [hardShiftReverseAmplitude, hwlo _ (hE ▸ he)] at hn
  exact ⟨he,hardShiftReverseCoeff_mem_boxes c hB hsmall hε he hc⟩

attribute [local irreducible] hardShiftReverseCoeff hardShiftOutputMap hardShiftToOutput in
set_option maxHeartbeats 900000 in
theorem hardShiftReverseRow_slab_domination (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} (hw : Measurable (fun k => w k a))
    (hwlo : ∀ k, energy k < ε → w k a = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v o z, ε ≤ o.1 → ‖hardShiftReverseAmplitude c B D v i a s w o z‖ ≤ C) :
    ∃ G : Space3 × Sample → ℝ≥0∞,
      (∫⁻ y, G y ∂(volume : Measure Space3).prod sampleMeasure) < ⊤ ∧
      ∀ᵐ y : Space3 × Sample ∂(volume : Measure Space3).prod sampleMeasure,
        Integrable (fun o => hardShiftReverseAmplitude c B D y.1 i a s w o y.2)
          hardShiftOutgoingFibreMeasure ∧
        ENNReal.ofReal ((∫ o, ‖hardShiftReverseAmplitude c B D y.1 i a s w o y.2‖
          ∂hardShiftOutgoingFibreMeasure)^2) ≤ G y := by
  let ρ := ε * (ε/c.mass)^6
  let O := hardShiftReverseOutgoingBox ε ρ D
  let Z := hardShiftReverseIncomingBox D
  let K : ℝ := C * hardShiftOutgoingFibreMeasure.real O
  have hO : MeasurableSet O := measurableSet_hardShiftReverseOutgoingBox _ _ _
  have hZ : MeasurableSet Z := measurableSet_hardShiftReverseIncomingBox _
  have hρ : 0 < ρ := by
    have hm := hardShift_mass_pos c
    unfold ρ
    positivity
  have hOfin := hardShiftReverseOutgoingBox_finite (ε := ε) (D := D) hρ
  have hZfin := hardShiftReverseIncomingBox_finite D
  refine ⟨Z.indicator (fun _ => ENNReal.ofReal (K^2)),?_,?_⟩
  · rw [lintegral_indicator_const hZ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZfin
  · apply ae_of_all _
    intro y
    let F : HardShiftOutgoingFibre → ℂ := fun o =>
      hardShiftReverseAmplitude c B D y.1 i a s w o y.2
    have hF : Measurable F := by
      have hm : Measurable (fun o : HardShiftOutgoingFibre => (y.1,o,y.2)) :=
        measurable_const.prodMk (measurable_id.prodMk measurable_const)
      exact (measurable_hardShiftReverseAmplitude c B D i a s hw).comp hm
    have hconst : Integrable (O.indicator (fun _ => C)) hardShiftOutgoingFibreMeasure :=
      (integrableOn_const hOfin.ne).integrable_indicator hO
    have hdom (o : HardShiftOutgoingFibre) : ‖F o‖ ≤ O.indicator (fun _ => C) o := by
      by_cases hn : F o = 0
      · rw [hn, norm_zero]
        exact indicator_nonneg (fun _ _ => hC) _
      · have h := hardShiftReverseAmplitude_support c hB hsmall hε hwlo hn
        rw [indicator_of_mem h.2.1]
        exact hbound _ _ _ h.1
    have hI := hconst.mono' hF.aestronglyMeasurable (ae_of_all _ hdom)
    refine ⟨hI,?_⟩
    by_cases hz : y ∈ Z
    · rw [indicator_of_mem hz]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) _ 2
      refine (integral_mono hI.norm hconst hdom).trans_eq ?_
      rw [integral_indicator_const _ hO, smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem hz]
      have hzero (o : HardShiftOutgoingFibre) : F o = 0 := by
        by_contra hn
        exact hz (hardShiftReverseAmplitude_support c hB hsmall hε hwlo hn).2.2
      change ENNReal.ofReal ((∫ o, ‖F o‖ ∂hardShiftOutgoingFibreMeasure)^2) ≤ 0
      simp only [hzero, norm_zero, integral_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero, le_refl]

theorem hardShiftReverseRow_sq_tendsto_of_slab_bound (c : Constants) {B ε D : ℝ}
    (hB : 0 < B) (hsmall : B ≤ c.mass/2) (hε : 0 < ε)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} (hw : Measurable (fun k => w k a))
    (hwlo : ∀ k, energy k < ε → w k a = 0) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v o z, ε ≤ o.1 → ‖hardShiftReverseAmplitude c B D v i a s w o z‖ ≤ C) :
    Tendsto (fun t => ∫⁻ y : Space3 × Sample,
      ENNReal.ofReal (‖hardShiftReverseRow c B D t y.1 i a s w y.2‖^2)
      ∂(volume : Measure Space3).prod sampleMeasure) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨G,hG,hdom⟩ := hardShiftReverseRow_slab_domination c hB hsmall hε i a s hw hwlo hC hbound
  exact hardShiftReverseRow_sq_tendsto_of_dominated c B D i a s hw hG hdom

theorem hardShiftReverseRow_memLp_of_dominated (c : Constants) (B D t : ℝ)
    (i : Fin 2) (a : Spins 3) (s : Spins 2) {w : Sector 3} (hw : Measurable (fun k => w k a))
    {G : Space3 × Sample → ℝ≥0∞}
    (hG : (∫⁻ y, G y ∂(volume : Measure Space3).prod sampleMeasure) < ⊤)
    (hdom : ∀ᵐ y : Space3 × Sample ∂(volume : Measure Space3).prod sampleMeasure,
      ENNReal.ofReal ((∫ o, ‖hardShiftReverseAmplitude c B D y.1 i a s w o y.2‖
        ∂hardShiftOutgoingFibreMeasure)^2) ≤ G y) :
    MemLp (fun y : Space3 × Sample => hardShiftReverseRow c B D t y.1 i a s w y.2) 2
      ((volume : Measure Space3).prod sampleMeasure) := by
  have hm := measurable_hardShiftReverseRow c B D t i a s hw
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.enorm_eq_ofReal (sq_nonneg _)]
  refine (lintegral_mono_ae (hdom.mono fun y hy => ?_)).trans_lt hG
  exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (hardShiftReverseRow_norm_le c B D t y.1 i a s w y.2) 2)).trans hy

end QG.Scalar.Scattering
