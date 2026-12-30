import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkEnergyMarginal
import QG.Boson.Removal.Modes

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Scattering

/-- The square of a pulled-back wave, with a real multiplier, is controlled
by the weighted Cartesian marginal. -/
theorem weighted_measure_wave_sq {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {κ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite κ] [SFinite ν] [SFinite ρ]
    {b : Z → Y} (hb : Measure.QuasiMeasurePreserving b ρ ν)
    {w : Z → ℝ} (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdom : (ρ.withDensity (fun z => ENNReal.ofReal (w z ^ 2))).map b ≤ C • ν)
    {F : X × Y → ℂ} (hF : MemLp F 2 (κ.prod ν)) :
    let f := fun z : X × Z => w z.2 * ‖F (z.1, b z.2)‖
    MemLp f 2 (κ.prod ρ) ∧
      (∫ z, (f z)^2 ∂κ.prod ρ) ≤ C.toReal * (∫ z, ‖F z‖^2 ∂κ.prod ν) := by
  intro f
  let W : Z → ℝ≥0∞ := fun z => ENNReal.ofReal (w z ^ 2)
  let ρw := ρ.withDensity W
  let B : X × Z → X × Y := Prod.map id b
  let g : X × Y → ℝ≥0∞ := fun z => ‖F z‖ₑ^2
  have hW : Measurable W := (hw.pow_const 2).ennreal_ofReal
  have hB : Measurable B := measurable_id.prodMap hb.measurable
  have : SFinite ρw := inferInstanceAs (SFinite (ρ.withDensity W))
  have hmap : (κ.prod ρw).map B ≤ C • (κ.prod ν) := by
    rw [← Measure.map_prod_map _ _ measurable_id hb.measurable, Measure.map_id, ← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl hdom
  have hFg := hF.of_measure_le_smul hC hmap
  have hg : AEMeasurable g ((κ.prod ρw).map B) := hFg.aestronglyMeasurable.enorm.pow_const 2
  have hgc : AEMeasurable (g ∘ B) (κ.prod ρw) := hg.comp_aemeasurable hB.aemeasurable
  have hprod : κ.prod ρw = (κ.prod ρ).withDensity (fun z => W z.2) :=
    prod_withDensity_right hW
  have hrewrite (z : X × Z) : ENNReal.ofReal (f z ^ 2) = W z.2 * (g ∘ B) z := by
    change ENNReal.ofReal ((w z.2 * ‖F (z.1, b z.2)‖)^2) =
      ENNReal.ofReal (w z.2^2) * ‖F (z.1, b z.2)‖ₑ^2
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  have hlin :
      (∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂κ.prod ρ) ≤
        C * ∫⁻ z, g z ∂κ.prod ν := by
    calc
      _ = ∫⁻ z, (g ∘ B) z ∂κ.prod ρw := by
        simp_rw [hrewrite]
        rw [hprod] at hgc ⊢
        exact (lintegral_withDensity_eq_lintegral_mul₀' (hW.comp measurable_snd).aemeasurable hgc).symm
      _ = ∫⁻ z, g z ∂(κ.prod ρw).map B := (lintegral_map' hg hB.aemeasurable).symm
      _ ≤ ∫⁻ z, g z ∂C • κ.prod ν := lintegral_mono' hmap le_rfl
      _ = _ := lintegral_smul_measure _ _
  have hgf : (∫⁻ z, g z ∂κ.prod ν) ≠ ⊤ := by
    simpa only [g, enorm_eq_self, Pi.pow_apply] using
      (hasFiniteIntegral_iff_enorm.mp
        (hF.integrable_enorm_pow (by decide : 2 ≠ 0)).hasFiniteIntegral).ne
  have hf₀ (z) : 0 ≤ f z := mul_nonneg (hw₀ _) (norm_nonneg _)
  have hfa : AEStronglyMeasurable f (κ.prod ρ) := by
    have h := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hb)
    exact (hw.comp measurable_snd).aestronglyMeasurable.mul h.norm
  have hi : Integrable (fun z => (f z)^2) (κ.prod ρ) := by
    refine ⟨hfa.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg (f _))]
    exact hlin.trans_lt (ENNReal.mul_lt_top hC.lt_top hgf.lt_top)
  refine ⟨(memLp_two_iff_integrable_sq_norm hfa).mpr (by simpa only [Real.norm_of_nonneg (hf₀ _)] using hi), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hfa.pow 2)]
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hgf) hlin
  rw [ENNReal.toReal_mul] at hh
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    (hF.aestronglyMeasurable.norm.pow 2)]
  simpa only [g, ENNReal.ofReal_pow (norm_nonneg (F _)), ofReal_norm] using hh

theorem dirac_le_count_on_modes {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (y : Y) : Measure.dirac y ≤ Measure.count := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [Measure.dirac_apply' _ hS]
  by_cases h : y ∈ S
  · rw [Set.indicator_of_mem h]
    exact (measure_mono (μ := Measure.count) (Set.singleton_subset_iff.mpr h)).trans' (by simp)
  · rw [Set.indicator_of_notMem h]
    exact zero_le

theorem map_mk_const_le_prod_count {Y Z S : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {μ : Measure Z} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {f : Z → Y} (hf : Measurable f) (s : S) {C : ℝ≥0∞} (h : μ.map f ≤ C • ν) :
    μ.map (fun z => (f z, s)) ≤ C • (ν.prod Measure.count) := by
  change μ.map ((fun y => (y, s)) ∘ f) ≤ _
  rw [← Measure.map_map measurable_prodMk_right hf, ← Measure.prod_dirac, ← Measure.prod_smul_left]
  exact Measure.prod_mono h (dirac_le_count_on_modes s)

theorem quasiMeasurePreserving_mk_const_count {Y Z S : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {μ : Measure Z} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {f : Z → Y} (hf : Measure.QuasiMeasurePreserving f μ ν) (s : S) :
    Measure.QuasiMeasurePreserving (fun z => (f z, s)) μ (ν.prod Measure.count) := by
  refine ⟨hf.measurable.prodMk measurable_const, ?_⟩
  change μ.map ((fun y => (y, s)) ∘ f) ≪ _
  rw [← Measure.map_map measurable_prodMk_right hf.measurable, ← Measure.prod_dirac]
  exact (hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl).trans
    (Measure.absolutelyContinuous_of_le (Measure.prod_mono le_rfl (dirac_le_count_on_modes s)))

theorem integral_mul_le_sqrt_integral_sq_mul {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf₀ : ∀ z, 0 ≤ f z) (hg₀ : ∀ z, 0 ≤ g z) :
    (∫ z, f z * g z ∂μ) ≤ Real.sqrt (∫ z, (f z)^2 ∂μ) * Real.sqrt (∫ z, (g z)^2 ∂μ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf₀) (ae_of_all _ hg₀)
    (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast] using h

end QG.Scalar.Scattering
