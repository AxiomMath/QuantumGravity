import QG.Scalar.Scattering.LateTime.Groups.LogMassMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The signed limits of the odd model singularity used in log-mass
principal-value comparisons. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

private theorem integral_exp_neg_cos (s : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.cos (s * x)) = (1 + s^2)⁻¹ := by
  let a : ℂ := -1 + (s : ℂ) * Complex.I
  have ha : a.re < 0 := by norm_num [a, Complex.add_re, Complex.mul_re]
  have hpoint (x : ℝ) : (Complex.exp (a * x)).re = Real.exp (-x) * Real.cos (s * x) := by
    simp [a, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  calc
    _ = ∫ x in Ioi (0 : ℝ), (Complex.exp (a * x)).re :=
      integral_congr_ae (Eventually.of_forall fun x => (hpoint x).symm)
    _ = (∫ x in Ioi (0 : ℝ), Complex.exp (a * x)).re :=
      integral_re (integrableOn_exp_mul_complex_Ioi ha 0)
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi ha, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      simp only [div_eq_mul_inv, neg_one_mul, Complex.neg_re, Complex.inv_re]
      have hreal : a.re = -1 := by simp [a, Complex.add_re, Complex.mul_re]
      have him : a.im = s := by simp [a, Complex.add_im, Complex.mul_im]
      simp [Complex.normSq_apply, hreal, him, pow_two]

private def dampedSin (s x : ℝ) : ℝ := Real.exp (-x) * Real.sin (s * x) / x

private theorem integrableOn_dampedSin (s : ℝ) : IntegrableOn (dampedSin s) (Ioi 0) := by
  have h : Measurable (dampedSin s) := by unfold dampedSin; fun_prop
  refine ((integrableOn_exp_neg_Ioi 0).mul_const |s|).mono' h.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx
  have hx' : 0 < x := hx
  rw [Real.norm_eq_abs, dampedSin, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hx']
  apply (div_le_iff₀ hx').mpr
  have hb := Real.abs_sin_le_abs (x := s * x)
  rw [abs_mul, abs_of_pos hx'] at hb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

private theorem hasDerivAt_integral_dampedSin (s : ℝ) :
    HasDerivAt (fun s => ∫ x in Ioi (0 : ℝ), dampedSin s x) (1 + s^2)⁻¹ s := by
  rw [← integral_exp_neg_cos s]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := dampedSin) (F' := fun s x => Real.exp (-x) * Real.cos (s * x))
    (bound := fun x => Real.exp (-x)) (s := univ) univ_mem ?_ (integrableOn_dampedSin s)
    ?_ ?_ (integrableOn_exp_neg_Ioi 0) ?_).2
  · apply Eventually.of_forall
    intro r
    have hm : Measurable (dampedSin r) := by unfold dampedSin; fun_prop
    exact hm.aestronglyMeasurable
  · have hc : Continuous fun x : ℝ => Real.exp (-x) * Real.cos (s * x) := by fun_prop
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall fun x r _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with x hx r _
    have hx' : 0 < x := hx
    have h := (((hasDerivAt_id r).mul_const x).sin.const_mul (Real.exp (-x))).div_const x
    have he : Real.exp (-x) * (Real.cos (r * x) * (1 * x)) / x =
        Real.exp (-x) * Real.cos (r * x) := by
      rw [one_mul, ← mul_assoc, mul_div_cancel_right₀ _ hx'.ne']
    simpa only [dampedSin, id_eq, he] using h

/-- Exponential damping gives the exact Dirichlet integral at every signed
frequency, including zero. -/
theorem integral_dampedSin (s : ℝ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.sin (s * x) / x) = Real.arctan s := by
  apply isOpen_univ.eqOn_of_deriv_eq (x := 0) isPreconnected_univ
    (fun r _ => (hasDerivAt_integral_dampedSin r).differentiableAt.differentiableWithinAt)
    (fun r _ => (Real.hasDerivAt_arctan r).differentiableAt.differentiableWithinAt)
  · intro r _
    exact (hasDerivAt_integral_dampedSin r).deriv.trans (by simp [one_div])
  · exact mem_univ _
  · simp [dampedSin]
  · exact mem_univ _

def oddRadialModel (s : ℝ) : ℂ :=
  ((2 / Real.pi * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.sin (s * x) / x : ℝ) : ℂ) * Complex.I

theorem tendsto_oddRadialModel_atTop : Tendsto oddRadialModel atTop (𝓝 Complex.I) := by
  have hmodel : oddRadialModel = fun s => ((2 / Real.pi * Real.arctan s : ℝ) : ℂ) * Complex.I := by
    funext s
    unfold oddRadialModel
    rw [integral_dampedSin]
  rw [hmodel]
  have h := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (2 / Real.pi))
  have he : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rw [he] at h'
  simpa using h'.mul_const Complex.I

theorem tendsto_oddRadialModel_atBot : Tendsto oddRadialModel atBot (𝓝 (-Complex.I)) := by
  have hmodel : oddRadialModel = fun s => ((2 / Real.pi * Real.arctan s : ℝ) : ℂ) * Complex.I := by
    funext s
    unfold oddRadialModel
    rw [integral_dampedSin]
  rw [hmodel]
  have h := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (2 / Real.pi))
  have he : 2 / Real.pi * (-(Real.pi / 2)) = -1 := by field_simp [Real.pi_ne_zero]
  rw [he] at h'
  simpa using h'.mul_const Complex.I

end QG.Scalar.Scattering
