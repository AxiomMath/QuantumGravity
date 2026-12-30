import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureResolventForm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The integrated relative resolvent as a logarithmic spectral cost. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Spectral
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

variable {H : Hilbert}

private def logarithmicFilter (x k : ℝ) : ℝ := max 0 k / (1 + x * max 0 k)

private theorem logarithmicFilter_integral (k : ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, logarithmicFilter x k) = Real.log (1 + max 0 k) := by
  let r := max 0 k
  have hD (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < 1 + x*r :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx.1 (le_max_left _ _))
  have hF (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivAt (fun x => Real.log (1 + x*r)) (logarithmicFilter x k) x := by
    have h := ((hasDerivAt_id x).mul_const r).const_add 1
    simpa [logarithmicFilter, r] using h.log (hD x hx).ne'
  have hC : ContinuousOn (fun x => logarithmicFilter x k) (Icc 0 1) :=
    continuousOn_const.div (by fun_prop) (fun x hx => (hD x hx).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hF x (by simpa only [uIcc_of_le zero_le_one] using hx))
    (hC.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_of_le zero_le_one] at hi
  simpa [r] using hi

private theorem logarithmicFilter_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℝ) :
    0 ≤ logarithmicFilter x k := by
  exact div_nonneg (le_max_left _ _) (by positivity)

/-- The exact logarithmic cost as a nonnegative integral, also valid
before checking a logarithmic moment on the input vector. -/
theorem areaDualForm_log_cost (A : Spectrum H) (hA : A.nonnegative) (b : H.E) :
    (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal
      (x⁻¹ * (∫ k, k / (x⁻¹+k) ∂A.law b))) =
    ∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b := by
  let μ := A.law b
  let ν := volume.restrict (Ioc (0 : ℝ) 1)
  let := A.finite b
  have hMeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (logarithmicFilter p.1 p.2)) := by
    unfold logarithmicFilter
    fun_prop
  have hInt (x : ℝ) (hx : 0 < x) : Integrable (logarithmicFilter x) μ := by
    refine (integrable_const x⁻¹).mono' (by unfold logarithmicFilter; exact (show Measurable _ by fun_prop).aestronglyMeasurable) (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (logarithmicFilter_nonneg hx.le k), logarithmicFilter]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hx.ne', one_mul]
    exact le_add_of_nonneg_left (inv_nonneg.mpr hx.le)
  have hν : ∀ᵐ x ∂ν, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hA' : ∀ᵐ k ∂μ, 0 ≤ k := positiveAE hA b
  change (∫⁻ x, ENNReal.ofReal (x⁻¹ * (∫ k, k / (x⁻¹+k) ∂μ)) ∂ν) = _
  calc
    _ = ∫⁻ x, ∫⁻ k, ENNReal.ofReal (logarithmicFilter x k) ∂μ ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hν] with x hx
      rw [← ofReal_integral_eq_lintegral_ofReal (hInt x hx.1)
          (ae_of_all _ (logarithmicFilter_nonneg hx.1.le)), ← integral_const_mul]
      congr 1
      apply integral_congr_ae
      filter_upwards [hA'] with k hk
      rw [logarithmicFilter, max_eq_right hk]
      have hden : 0 < x⁻¹+k := add_pos_of_pos_of_nonneg (inv_pos.mpr hx.1) hk
      have hx' : 0 < x := hx.1
      have hden' : 0 < 1+x*k := by positivity
      field_simp [hx'.ne', hden.ne', hden'.ne']
    _ = ∫⁻ k, ∫⁻ x, ENNReal.ofReal (logarithmicFilter x k) ∂ν ∂μ :=
      lintegral_lintegral_swap hMeas.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hA'] with k hk
      have hc : ContinuousOn (fun x => logarithmicFilter x k) (Icc 0 1) := by
        unfold logarithmicFilter
        exact continuousOn_const.div (by fun_prop) (fun x hx => by
          have := hx.1
          positivity)
      have hInt' : Integrable (fun x => logarithmicFilter x k) ν :=
        (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hnon : 0 ≤ᵐ[ν] fun x => logarithmicFilter x k := by
        filter_upwards [hν] with x hx
        exact logarithmicFilter_nonneg hx.1.le k
      rw [← ofReal_integral_eq_lintegral_ofReal hInt' hnon]
      change ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 1, logarithmicFilter x k) = _
      rw [logarithmicFilter_integral, max_eq_right hk]

/-- Monotonicity of the full logarithmic cost follows from the form
comparison on the original Hilbert space, with no spectral moment
hypothesis on the lower operator. -/
theorem areaDualForm_log_cost_le (A B : Spectrum H) (hA : A.nonnegative) (hB : B.nonnegative)
    (hAB : ∀ z t, Graph B.root z t → ∃ r, Graph A.root z r ∧ ‖r‖ ≤ ‖t‖) (b : H.E) :
    (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
      ∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂B.law b := by
  rw [← areaDualForm_log_cost A hA b, ← areaDualForm_log_cost B hB b]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with x hx
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (areaDualForm_resolvent_le A B hA hB hAB (inv_pos.mpr hx.1) b) (inv_nonneg.mpr hx.1.le))

end QG.Scalar.Laboratory.Enlargement
