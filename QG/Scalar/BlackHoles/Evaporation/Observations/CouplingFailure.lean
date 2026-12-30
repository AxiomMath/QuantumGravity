import QG.Canonical.BlackHoles.ClockReadings
import Mathlib.MeasureTheory.Measure.Sub

/-! Complete a partial joint power law without discarding its bad readings. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Evaporation

/-- Finish the joint count and energy law by coupling the two residual
marginals independently. The good law may have arbitrary correlations.
The full cost pays the missing probability times the squared price cap. -/
theorem completePriceCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (good : Measure (ℝ × ℝ)) (K : ℝ)
    (hfst : good.map Prod.fst ≤ μ) (hsnd : good.map Prod.snd ≤ ν)
    (hμ : ∀ᵐ a ∂μ, a ∈ Icc (0 : ℝ) K) (hν : ∀ᵐ b ∂ν, b ∈ Icc (0 : ℝ) K) :
    ∃ law : Measure (ℝ × ℝ), IsProbabilityMeasure law ∧ law.map Prod.fst = μ ∧
      law.map Prod.snd = ν ∧ good ≤ law ∧
      (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂law) ≤
        (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂good) +
          ENNReal.ofReal (K ^ 2) * (1 - good univ) := by
  let μr := μ - good.map Prod.fst
  let νr := ν - good.map Prod.snd
  let d := 1 - good univ
  let bad := d⁻¹ • μr.prod νr
  have hfg : (good.map Prod.fst) univ = good univ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hsg : (good.map Prod.snd) univ = good univ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  let : IsFiniteMeasure (good.map Prod.fst) := isFiniteMeasure_of_le μ hfst
  let : IsFiniteMeasure (good.map Prod.snd) := isFiniteMeasure_of_le ν hsnd
  let : IsFiniteMeasure μr := isFiniteMeasure_of_le μ Measure.sub_le
  let : IsFiniteMeasure νr := isFiniteMeasure_of_le ν Measure.sub_le
  have hμr : μr univ = d := by
    rw [show μr = μ - good.map Prod.fst from rfl, Measure.sub_apply MeasurableSet.univ hfst,
      measure_univ, hfg]
  have hνr : νr univ = d := by
    rw [show νr = ν - good.map Prod.snd from rfl, Measure.sub_apply MeasurableSet.univ hsnd,
      measure_univ, hsg]
  have hdf : d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have halg (a : Measure ℝ) (ha : a univ = d) : d⁻¹ • (d • a) = a := by
    by_cases hz : d = 0
    · have h0 : a = 0 := Measure.measure_univ_eq_zero.mp (ha.trans hz)
      simp [h0]
    · rw [smul_smul, ENNReal.inv_mul_cancel hz hdf, one_smul]
  have hb₁ : bad.map Prod.fst = μr := by
    rw [show bad = d⁻¹ • (μr.prod νr) from rfl, Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod, hνr, halg μr hμr]
  have hb₂ : bad.map Prod.snd = νr := by
    rw [show bad = d⁻¹ • (μr.prod νr) from rfl, Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod, hμr, halg νr hνr]
  have hbad : bad univ = d := by
    rw [← hμr, ← hb₁, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  let law := good + bad
  have hl₁ : law.map Prod.fst = μ := by
    rw [show law = good + bad from rfl, Measure.map_add _ _ measurable_fst, hb₁, add_comm]
    exact Measure.sub_add_cancel_of_le hfst
  have hl₂ : law.map Prod.snd = ν := by
    rw [show law = good + bad from rfl, Measure.map_add _ _ measurable_snd, hb₂, add_comm]
    exact Measure.sub_add_cancel_of_le hsnd
  have hprob : IsProbabilityMeasure law := by
    constructor
    rw [← show (law.map Prod.fst) univ = law univ by simp [Measure.map_apply measurable_fst],
      hl₁, measure_univ]
  refine ⟨law, hprob, hl₁, hl₂, Measure.le_add_right le_rfl, ?_⟩
  have hμr' := ae_mono (show μr ≤ μ from Measure.sub_le) hμ
  have hνr' := ae_mono (show νr ≤ ν from Measure.sub_le) hν
  have hu : ∀ᵐ p ∂bad, p.1 ∈ Icc (0 : ℝ) K :=
    ae_of_ae_map measurable_fst.aemeasurable (hb₁.symm ▸ hμr')
  have hv : ∀ᵐ p ∂bad, p.2 ∈ Icc (0 : ℝ) K :=
    ae_of_ae_map measurable_snd.aemeasurable (hb₂.symm ▸ hνr')
  have hcost :
      (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂bad) ≤ ENNReal.ofReal (K ^ 2) * d := by
    rw [← hbad, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hu, hv] with p hp hq
    have ha : |p.1 - p.2| ≤ K := by
      rw [abs_le]
      exact ⟨by linarith only [hp.1, hq.2], by linarith only [hp.2, hq.1]⟩
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  change (∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(good + bad)) ≤ _
  rw [lintegral_add_measure]
  exact add_le_add (le_refl _) hcost

end QG.Scalar.Evaporation
