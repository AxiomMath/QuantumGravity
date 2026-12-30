import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPrimalValue
import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockResolventLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The original ordinary scalar interval relative integral over all
coherent occupations, with the physical compact resolvent parameter. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open scoped BigOperators

namespace QG.Scalar.Laboratory

open private resolventLog_continuousOn from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockResolventLog
open private spectralDensity_integral multiplier_bounds multiplier_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualValue
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private physicalEquiv_apply from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitPhysicalTomita

private abbrev ν := (volume : Measure ℝ).restrict (Ioc 0 1)

private theorem resolventLog_norm_budget {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {q ρ : X → ℝ} (hq : Measurable q)
    (hρ : AEStronglyMeasurable ρ μ) (hMoment : Integrable (fun p => ρ p * q p) μ) :
    Integrable (fun x => ∫ p, ρ p * areaMonopoleFockResolventLog x (q p) ∂μ) ν ∧
    (∫ x, ‖∫ p, ρ p * areaMonopoleFockResolventLog x (q p) ∂μ‖ ∂ν) ≤
      ∫ p, ‖ρ p * q p‖ ∂μ := by
  let F (p : X × ℝ) := ρ p.1 * areaMonopoleFockResolventLog p.2 (q p.1)
  have hFm : AEStronglyMeasurable F (μ.prod ν) := by
    have ha : Measurable (fun p : X × ℝ => areaMonopoleFockResolventLog p.2 (q p.1)) := by
      unfold areaMonopoleFockResolventLog
      fun_prop
    exact hρ.comp_fst.mul ha.aestronglyMeasurable
  have hRow (p : X) :
      (∫ x, ‖F (p,x)‖ ∂ν) = ‖ρ p * q p‖ := by
    change (∫ x in Ioc (0 : ℝ) 1, ‖ρ p * areaMonopoleFockResolventLog x (q p)‖) = _
    simp_rw [norm_mul]
    rw [integral_const_mul]
    congr 1
    exact areaMonopoleFockResolventLog_integral_norm (q p)
  have hInt : Integrable F (μ.prod ν) := by
    refine (integrable_prod_iff hFm).mpr ⟨ae_of_all _ fun p => ?_, ?_⟩
    · exact (((resolventLog_continuousOn (q p)).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self).const_mul (ρ p)
    · simpa only [hRow] using hMoment.norm
  refine ⟨hInt.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ x, (∫ p, ‖F (p,x)‖ ∂μ) ∂ν :=
      integral_mono hInt.integral_prod_right.norm hInt.norm.integral_prod_right
        (fun x => norm_integral_le_integral_norm (fun p => F (p,x)))
    _ = ∫ p, ‖ρ p * q p‖ ∂μ := by
      rw [← integral_integral_swap (f := fun p x => ‖F (p,x)‖) hInt.norm]
      exact integral_congr_ae (ae_of_all _ hRow)

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

private theorem spectralWeight_total (B : FlatInverse e H I) (t : ℝ)
    (a : AreaMonopoleOneBody B t) :
    HasSum (fun n : ℕ => areaMonopoleFockSpectralMass B t n a *
      ∫ p, areaMonopoleFockSpectralDensity B t a p ∂areaMonopoleFockFrequencyMeasure c n) 1 := by
  have hExp : HasSum (fun n : ℕ => (‖a‖^2)^n / n.factorial) (Real.exp (‖a‖^2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := hExp.mul_left (Real.exp (-‖a‖^2))
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun n => ?_
  rw [spectralDensity_integral, areaMonopoleFockSpectralMass]
  ring

/-- A weighted first absolute moment suffices for the entire original
ordinary relative test. Its value is the signed one-body moment on the
same covariance measure. -/
theorem areaMonopoleFockOrdinaryEntropy_eq_firstMoment (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t)
    (hMoment : Integrable (fun p => ‖(areaMonopoleLogitPhysicalEquiv B t).symm
      (u : AreaMonopoleOneBody B t) p‖^2 * (2 * Real.pi * p)) (areaMonopoleLogitMeasure c)) :
    (∫ v in Ioo (0 : ℝ) 1,
      (areaMonopoleFockPrimalSupremum B t u ((1-v)/v) - v) / (v*(1-v))) =
      ∫ p, ‖(areaMonopoleLogitPhysicalEquiv B t).symm (u : AreaMonopoleOneBody B t) p‖^2 *
        (2 * Real.pi * p) ∂areaMonopoleLogitMeasure c := by
  let a : AreaMonopoleOneBody B t := u
  let v := (areaMonopoleLogitPhysicalEquiv B t).symm a
  let μ := areaMonopoleLogitMeasure c
  let ρ := fun p => ‖v p‖^2
  let q := fun p => (2 * Real.pi * p)
  let μn := areaMonopoleFockFrequencyMeasure c
  let W := fun n => areaMonopoleFockSpectralMass B t n a
  let F (n : ℕ) (y : ℝ) := W n * ∫ p, areaMonopoleFockSpectralDensity B t a p *
    areaMonopoleFockResolventLog y (areaMonopoleFockFrequency p) ∂μn n
  let M (n : ℕ) := W n * ∫ p : Fin n → ℝ,
    (∏ i, ρ (p i)) * ∑ i, |q (p i)| ∂μn n
  have hρ : Integrable ρ μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hM : Integrable (fun p => ρ p * |q p|) μ := by
    refine hMoment.norm.congr (ae_of_all _ fun p => ?_)
    exact (norm_mul (ρ p) (q p)).trans (congrArg (· * |q p|) (Real.norm_of_nonneg (sq_nonneg _)))
  have hSumM : Summable M := (areaResolvent_coherent_firstMoment μ hρ hM).summable.congr
    (fun n => by
      have hm := lp_sq (Lp.memLp v)
      rw [Lp.toLp_coeFn, show ‖v‖ = ‖a‖ from (areaMonopoleLogitPhysicalEquiv B t).symm.norm_map a] at hm
      change ‖a‖ ^ 2 = ∫ p, ρ p ∂μ at hm
      dsimp only [M, W, areaMonopoleFockSpectralMass]
      rw [← hm])
  have hQ (n : ℕ) : Measurable (areaMonopoleFockFrequency (n := n)) := by
    unfold areaMonopoleFockFrequency
    fun_prop
  have hInt (n : ℕ) : Integrable (fun p =>
      areaMonopoleFockSpectralDensity B t a p * areaMonopoleFockFrequency p) (μn n) := by
    cases n with
    | zero => simp [areaMonopoleFockFrequency]
    | succ n => exact (areaResolvent_spectralProduct_firstMoment μ hρ hMoment n).1
  have hW (n : ℕ) : 0 ≤ W n := by dsimp [W, areaMonopoleFockSpectralMass]; positivity
  have hF (n : ℕ) :
      Integrable (F n) ν ∧ (∫ y, ‖F n y‖ ∂ν) ≤ M n := by
    have hb := resolventLog_norm_budget (μn n) (hQ n)
      (areaMonopoleFockSpectralDensity_integrable B t n a).aestronglyMeasurable (hInt n)
    refine ⟨hb.1.const_mul _, ?_⟩
    simp only [F, norm_mul, Real.norm_of_nonneg (hW n), integral_const_mul]
    refine mul_le_mul_of_nonneg_left (hb.2.trans ?_) (hW n)
    have hAbs : Integrable (fun p : Fin n → ℝ => (∏ i, ρ (p i)) * ∑ i, |q (p i)|) (μn n) := by
      cases n with
      | zero => simp
      | succ n => exact (areaResolvent_spectralProduct_firstMoment μ hρ hM n).1
    refine integral_mono (hInt n).norm hAbs fun p => ?_
    have hD : 0 ≤ areaMonopoleFockSpectralDensity B t a p :=
      Finset.prod_nonneg fun i _ => sq_nonneg _
    rw [norm_mul, Real.norm_of_nonneg hD, Real.norm_eq_abs, areaMonopoleFockFrequency]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hD
  have hFS : Summable (fun n => ∫ y, ‖F n y‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => (hF n).2) hSumM
  have hValue (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (∑' n, F n y) =
        (areaMonopoleFockPrimalSupremum B t u ((1-y)/y) - y) / (y*(1-y)) := by
    have hS : 0 < (1-y)/y := div_pos (sub_pos.mpr hy.2) hy.1
    have hV := ((areaMonopoleFockPrimalSupremum_hasSum B t u hS).sub
      ((spectralWeight_total B t a).mul_left y)).div_const (y*(1-y))
    rw [mul_one] at hV
    refine (hV.congr_fun (fun n => ?_)).tsum_eq
    have hBase := areaMonopoleFockSpectralDensity_integrable B t n a
    have hMult : Integrable (fun p => areaMonopoleFockSpectralDensity B t a p *
        areaMonopoleFockResolventMultiplier ((1-y)/y) (areaMonopoleFockFrequency p)) (μn n) := by
      refine hBase.norm.mono' (hBase.aestronglyMeasurable.mul ?_) (ae_of_all _ fun p => ?_)
      · exact ((multiplier_continuous hS).measurable.comp (hQ n)).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (by rw [Real.norm_of_nonneg (multiplier_bounds hS _).1]; exact (multiplier_bounds hS _).2)
    dsimp only [F]
    simp_rw [areaMonopoleFockResolventLog_eq_centered hy]
    simp_rw [← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub hMult (hBase.mul_const y), integral_mul_const]
    ring
  rw [restrict_Ioo_eq_restrict_Ioc]
  change (∫ y, _ ∂ν) = _
  have hAE : (fun y => ∑' n, F n y) =ᵐ[ν]
      fun y => (areaMonopoleFockPrimalSupremum B t u ((1-y)/y) - y) / (y*(1-y)) := by
    rw [show ν = (volume : Measure ℝ).restrict (Ioo 0 1) from restrict_Ioo_eq_restrict_Ioc.symm]
    exact (ae_restrict_mem measurableSet_Ioo).mono hValue
  rw [← integral_congr_ae hAE, ← integral_tsum_of_summable_integral_norm (fun n => (hF n).1) hFS]
  have hSingle (n : ℕ) : (∫ y, F n y ∂ν) =
      W n * ∫ p, areaMonopoleFockSpectralDensity B t a p * areaMonopoleFockFrequency p ∂μn n := by
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    have hD : Measurable (areaMonopoleFockSpectralDensity B t a (n := n)) := by
      unfold areaMonopoleFockSpectralDensity
      exact Finset.measurable_prod _ fun i _ =>
        ((Lp.stronglyMeasurable v).measurable.comp (measurable_pi_apply i)).norm.pow_const 2
    exact areaMonopoleFockResolventLog_integrate_spectrum (μn n) (hQ n) hD (hInt n)
  simp_rw [hSingle]
  exact (areaMonopoleFockSpectral_firstMoment B t a hMoment).tsum_eq

/-- Ordinary scalar interval relative entropy for the original compact
real profile, evaluated with the exact logit Dirichlet norm. -/
theorem areaMonopoleFockOrdinaryEntropy_test (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) :
    let u : areaMonopolePhysicalLogitRealSpan B t := ⟨areaMonopolePhysicalLogitTest B t f,
      subset_closure (Submodule.subset_span (mem_range_self f))⟩
    (∫ v in Ioo (0 : ℝ) 1,
      (areaMonopoleFockPrimalSupremum B t u ((1-v)/v) - v) / (v*(1-v))) =
      (2 * Real.pi / c.hbar) * ∫ p, |deriv f.1 p|^2 := by
  intro u
  have hU : (areaMonopoleLogitPhysicalEquiv B t).symm (u : AreaMonopoleOneBody B t) =
      areaMonopoleLogitTestFrequency c f :=
    (LinearIsometryEquiv.symm_apply_eq _).mpr (physicalEquiv_apply B t f).symm
  obtain ⟨hInt,hValue⟩ := areaMonopoleLogitTest_firstMoment c f
  rw [areaMonopoleFockOrdinaryEntropy_eq_firstMoment B t u (by simpa only [hU] using hInt), hU]
  exact hValue

/-- The manuscript's positive resolvent parameter and weight give
the same subtracted relative integral as the compact parameter. -/
theorem areaResolvent_relativeIntegral_compact (Q : ℝ → ℝ) :
    (∫ s in Ioi (0 : ℝ), (Q s - 1/(1+s))/s) =
      ∫ v in Ioo (0 : ℝ) 1, (Q ((1-v)/v) - v)/(v*(1-v)) := by
  let g := fun v : ℝ => (1-v)/v
  let g' := fun v : ℝ => -(v^2)⁻¹
  have hD (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : HasDerivAt g (g' v) v := by
    have hd := ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)).div
      (hasDerivAt_id v) hv.1.ne'
    have he : ((0-1)*v-(1-v)*1)/(v^2) = -(v^2)⁻¹ := by
      rw [show (0-1)*v-(1-v)*1 = -1 by ring, neg_div, one_div]
    change HasDerivAt g (((0-1)*v-(1-v)*1)/(v^2)) v at hd
    rwa [he] at hd
  have hInjective : InjOn g (Ioo 0 1) := by
    intro v hv w hw h
    have he := (div_eq_div_iff hv.1.ne' hw.1.ne').mp h
    linarith only [he]
  have hImage : g '' Ioo 0 1 = Ioi (0 : ℝ) := by
    ext s
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact div_pos (sub_pos.mpr hv.2) hv.1
    · intro hs
      have hss : 0 < s := hs
      have h1 : 0 < 1+s := by positivity
      refine ⟨(1+s)⁻¹, ⟨inv_pos.mpr h1, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
      dsimp only [g]
      field_simp [h1.ne']
      ring
  have hJ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v hv => (hD v hv).hasDerivWithinAt) hInjective (fun s => (Q s - 1/(1+s))/s)
  rw [hImage] at hJ
  rw [hJ]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hInv : 1/(1+g v) = v := by
    have he : 1+g v = 1/v := by dsimp only [g]; field_simp [hv.1.ne']; ring
    rw [he, one_div_div, div_one]
  rw [smul_eq_mul, hInv]
  have hneg : g' v ≤ 0 := neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg v))
  rw [abs_of_nonpos hneg]
  simp only [g', neg_neg]
  have hV := hv.1.ne'
  have hW := (sub_pos.mpr hv.2).ne'
  change (v^2)⁻¹ * ((Q (g v)-v)/((1-v)/v)) = _
  field_simp [hV,hW]
  rfl

/-- The positive-resolvent relative integral on the original installed
compact real profile gives the uncut scalar Dirichlet value. -/
theorem areaMonopoleFockOrdinaryEntropy_relative_test (B : FlatInverse e H I) (t : ℝ)
    (f : AreaMonopoleLogitTest) :
    let u : areaMonopolePhysicalLogitRealSpan B t := ⟨areaMonopolePhysicalLogitTest B t f,
      subset_closure (Submodule.subset_span (mem_range_self f))⟩
    (∫ s in Ioi (0 : ℝ), (areaMonopoleFockPrimalSupremum B t u s - 1/(1+s))/s) =
      (2 * Real.pi / c.hbar) * ∫ p, |deriv f.1 p|^2 := by
  intro u
  rw [areaResolvent_relativeIntegral_compact]
  exact areaMonopoleFockOrdinaryEntropy_test B t f

end QG.Scalar.Laboratory
