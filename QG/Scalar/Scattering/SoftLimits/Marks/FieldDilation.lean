import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Oscillatory field integrals with degree-one homogeneous phases. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private cis_integral_tendsto from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSplitPairPhase

private theorem dilation_average_change {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Shell n → E) {r : ℝ} (hr : 0 < r) :
    (∫ k, r ^ Module.finrank ℝ (Shell n) • f (r • k)) = ∫ k, f k := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume f r (hR := hr.le),
    smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_smul]

private theorem field_dilation_measurable {ι : Type} {n : ℕ} {l : Filter ι}
    [l.IsCountablyGenerated] (e : ι → Shell n → ℝ) (he : ∀ t, Measurable (e t))
    (hd : ∀ t (r : ℝ), 0 < r → ∀ k, e t (r • k) = r * e t k)
    (ht : ∀ᵐ k ∂volume, Tendsto (fun t => e t k) l (cocompact ℝ))
    {f : Shell n → ℂ} (hm : Measurable f) (hf : Integrable f) :
    Tendsto (fun t => ∫ k, cis (e t k) * f k) l (𝓝 0) := by
  let R := Ioo (1 : ℝ) 2
  let ν := volume.restrict R
  let N := Module.finrank ℝ (Shell n)
  let A (p : ℝ × Shell n) : ℂ := p.1 ^ N • f (p.1 • p.2)
  let G (t : ι) (p : ℝ × Shell n) := cis (e t p.2 * p.1) * A p
  have hR : MeasurableSet R := measurableSet_Ioo
  have hpos : ∀ᵐ r ∂ν, 0 < r := by
    filter_upwards [ae_restrict_mem hR] with r hr
    exact zero_lt_one.trans hr.1
  have hA : Measurable A :=
    (measurable_fst.pow_const N).smul (hm.comp (measurable_fst.smul measurable_snd))
  have hAint : Integrable A (ν.prod volume) := by
    apply (integrable_prod_iff hA.aestronglyMeasurable).2
    constructor
    · filter_upwards [hpos] with r hr
      have hi : Integrable (fun k => f (r • k)) :=
        (integrable_comp_smul_iff volume f hr.ne').2 hf
      exact hi.smul (r ^ N : ℝ)
    · have hc : Integrable (fun _ : ℝ => ∫ k, ‖f k‖) ν :=
        integrableOn_const measure_Ioo_lt_top.ne
      apply hc.congr
      filter_upwards [hpos] with r hr
      symm
      calc
        (∫ k, ‖A (r,k)‖) = ∫ k, r ^ N • ‖f (r • k)‖ := by
          simp only [A, norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le _), smul_eq_mul]
        _ = _ := dilation_average_change (fun k => ‖f k‖) hr
  have hcis (a : ℝ) : ‖cis a‖ = 1 := Complex.norm_exp_I_mul_ofReal a
  have hc : Continuous cis := by
    unfold cis
    fun_prop
  have hG (t : ι) : Integrable (G t) (ν.prod volume) := by
    refine hAint.bdd_mul (c := 1) ?_ (.of_forall fun _ => (hcis _).le)
    exact (hc.measurable.comp
      (((he t).comp measurable_snd).mul measurable_fst)).aestronglyMeasurable
  have havg (t : ι) : (∫ k, ∫ r, G t (r,k) ∂ν) = ∫ k, cis (e t k) * f k := by
    rw [← integral_prod_symm _ (hG t), integral_prod _ (hG t)]
    have hinner : ∀ᵐ r ∂ν, (∫ k, G t (r,k)) = ∫ k, cis (e t k) * f k := by
      filter_upwards [hpos] with r hr
      calc
        (∫ k, G t (r,k)) = ∫ k, r ^ N • (cis (e t (r • k)) * f (r • k)) := by
          apply integral_congr_ae
          refine .of_forall fun k => ?_
          simp only [G, A, hd t r hr, mul_comm (e t k) r, mul_smul_comm]
        _ = _ := dilation_average_change (fun k => cis (e t k) * f k) hr
    rw [integral_congr_ae hinner, integral_const]
    have hvol : ν.real univ = 1 := by
      rw [measureReal_def, show ν univ = volume R by simp [ν], Real.volume_Ioo]
      norm_num
    rw [hvol, one_smul]
  have hlim : ∀ᵐ k ∂volume, Tendsto (fun t => ∫ r, G t (r,k) ∂ν) l (𝓝 0) := by
    filter_upwards [ht] with k hk
    have hneg : Tendsto (fun t => -e t k) l (cocompact ℝ) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff] at hk ⊢
      simpa only [Function.comp_def, norm_neg] using hk
    refine ((cis_integral_tendsto (R.indicator (fun r => A (r,k)))).comp hneg).congr
      fun t => ?_
    change (∫ r, cis (-(-e t k * r)) * R.indicator (fun r => A (r,k)) r) =
      ∫ r in R, G t (r,k)
    rw [← integral_indicator hR]
    apply integral_congr_ae
    refine .of_forall fun r => ?_
    by_cases hr : r ∈ R <;> simp [G, hr]
  have hfinal : Tendsto (fun t => ∫ k, ∫ r, G t (r,k) ∂ν) l (𝓝 0) := by
    rw [← integral_zero (Shell n) ℂ]
    refine tendsto_integral_filter_of_dominated_convergence (fun k => ∫ r, ‖A (r,k)‖ ∂ν)
      (.of_forall fun t => (hG t).integral_prod_right.aestronglyMeasurable) ?_
      hAint.integral_norm_prod_right hlim
    refine .of_forall fun t => .of_forall fun k => ?_
    calc
      ‖∫ r, G t (r,k) ∂ν‖ ≤ ∫ r, ‖G t (r,k)‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ r, ‖A (r,k)‖ ∂ν := by simp only [G, norm_mul, hcis, one_mul]
  exact hfinal.congr havg

/-- A measurable degree-one phase escaping almost everywhere makes the
integral against any integrable shell amplitude tend to zero. -/
theorem field_dilation {ι : Type} {n : ℕ} {l : Filter ι} [l.IsCountablyGenerated]
    (e : ι → Shell n → ℝ) (he : ∀ t, Measurable (e t))
    (hd : ∀ t (r : ℝ), 0 < r → ∀ k, e t (r • k) = r * e t k)
    (ht : ∀ᵐ k ∂volume, Tendsto (fun t => e t k) l (cocompact ℝ))
    {f : Shell n → ℂ} (hf : Integrable f) :
    Tendsto (fun t => ∫ k, cis (e t k) * f k) l (𝓝 0) := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg := hf.aestronglyMeasurable.ae_eq_mk
  refine (field_dilation_measurable e he hd ht hf.aestronglyMeasurable.measurable_mk
    (hf.congr hfg)).congr fun t => ?_
  apply integral_congr_ae
  filter_upwards [hfg] with k hk
  exact congrArg (fun a => cis (e t k) * a) hk.symm

end QG.Scalar.Scattering
