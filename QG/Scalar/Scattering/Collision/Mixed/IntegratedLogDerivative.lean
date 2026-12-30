import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A locally uniform integral bound on the next two jets gives an
integrable majorant without requiring a pointwise bound independent of
the physical variables. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Scattering

theorem hasDerivAt_integral_of_two_integrable_logJets
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    (F G H : ℝ → Z → ℂ) {a b x C : ℝ} (ha : a < x) (hb : x < b)
    (hFm : ∀ y ∈ Icc a b, AEStronglyMeasurable (F y) μ)
    (hFi : Integrable (F x) μ) (hGi : Integrable (G x) μ)
    (hHm : Measurable (Function.uncurry H))
    (hH : ∀ y ∈ Icc a b, Integrable (H y) μ ∧ (∫ z, ‖H y z‖ ∂μ) ≤ C)
    (hD : ∀ᵐ z ∂μ, ∀ y ∈ Icc a b, HasDerivAt (fun s => F s z) (G y z) y)
    (hD' : ∀ᵐ z ∂μ, ∀ y ∈ Icc a b, HasDerivAt (fun s => G s z) (H y z) y) :
    HasDerivAt (fun y => ∫ z, F y z ∂μ) (∫ z, G x z ∂μ) x := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  have hν : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc : IsCompact (Icc a b)).measure_lt_top⟩
  let h (y : ℝ) : ℝ := ∫ z, ‖H y z‖ ∂μ
  have hhm : AEStronglyMeasurable h ν :=
    (hHm.norm.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
  have hhi : Integrable h ν := by
    refine (integrable_const C : Integrable (fun _ : ℝ => C) ν).mono' hhm ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hH y hy).2
  have hProd : Integrable (Function.uncurry H) (ν.prod μ) := by
    refine (integrable_prod_iff hHm.aestronglyMeasurable).mpr ⟨?_,hhi⟩
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc a b) measurableSet_Icc] with y hy
    exact (hH y hy).1
  let W (z : Z) := ‖G x z‖ + ∫ y in Icc a b, ‖H y z‖
  have hW : Integrable W μ := hGi.norm.add hProd.swap.integral_norm_prod_left
  have hNear : Icc a b ∈ 𝓝 x := Icc_mem_nhds ha hb
  have hNearMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    (show ∀ᶠ y in 𝓝 x, y ∈ Icc a b from hNear).mono hFm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hNear hNearMeas
    hFi hGi.aestronglyMeasurable ?_ hW hD).2
  filter_upwards [hD', hProd.prod_left_ae] with z hz hi
  intro y hy
  have hxy : uIcc x y ⊆ Icc a b := uIcc_subset_Icc (mem_Icc.mpr ⟨ha.le,hb.le⟩) hy
  have hsub : uIoc x y ⊆ Icc a b := uIoc_subset_uIcc.trans hxy
  have hInterval : IntervalIntegrable (fun s => H s z) volume x y :=
    intervalIntegrable_iff.mpr (Integrable.mono_measure hi (Measure.restrict_mono hsub le_rfl))
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hz s (hxy hs)) hInterval
  calc
    ‖G y z‖ ≤ ‖G x z‖ + ‖G y z - G x z‖ := by
      have he : G x z + (G y z-G x z) = G y z := by abel
      simpa only [he] using (norm_add_le (G x z) (G y z-G x z))
    _ ≤ ‖G x z‖ + ∫ s in uIoc x y, ‖H s z‖ := by
      rw [← hf]
      exact add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm_uIoc)
    _ ≤ W z := add_le_add le_rfl (setIntegral_mono_set hi.norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hsub))

end QG.Scalar.Scattering
