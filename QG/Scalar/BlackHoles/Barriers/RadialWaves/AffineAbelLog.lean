import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real Abel logarithm for the affine vacuum, with its normalization
fixed by a subtraction at zero separation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Barriers

private theorem integral_abel_sin {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∫ k in Ioi (0 : ℝ), Real.exp (-ε*k) * Real.sin (s*k)) = s/(ε^2+s^2) := by
  let a : ℂ := ((-ε : ℝ) : ℂ) + (s : ℂ)*Complex.I
  have ha₁ : a.re = -ε := by simp [a,Complex.add_re,Complex.mul_re]
  have ha₂ : a.im = s := by simp [a,Complex.add_im,Complex.mul_im]
  have ha : a.re < 0 := ha₁ ▸ neg_lt_zero.mpr hε
  have he (x : ℝ) : (Complex.exp (a*x)).im = Real.exp (-ε*x) * Real.sin (s*x) := by
    simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,ha₁,ha₂]
  simp_rw [← he]
  have h := integral_im (integrableOn_exp_mul_complex_Ioi ha 0)
  change (∫ k in Ioi (0:ℝ), (Complex.exp (a*k)).im) =
    (∫ k in Ioi (0:ℝ), Complex.exp (a*k)).im at h
  rw [h, integral_exp_mul_complex_Ioi ha,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div,Complex.neg_im,
    Complex.inv_im,Complex.normSq_apply,ha₁,ha₂]
  simp only [neg_div,neg_neg,neg_mul_neg,pow_two]

/-- The frequency integrand for the difference between a nonzero and zero
separation, with positive Abel regulator. The measure is Lebesgue dk. -/
def affineAbelLogDensity (ε s k : ℝ) : ℝ :=
  Real.exp (-ε*k) * (Real.cos (s*k)-1)/k

theorem affineAbelLogDensity_integrable {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    IntegrableOn (affineAbelLogDensity ε s) (Ioi 0) := by
  have hm : Measurable (affineAbelLogDensity ε s) := by unfold affineAbelLogDensity; fun_prop
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mul_const |s|).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk
  have hk' : 0 < k := hk
  rw [Real.norm_eq_abs,affineAbelLogDensity,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_pos hk']
  apply (div_le_iff₀ hk').mpr
  have hc := Real.abs_cos_sub_cos_le (s*k) 0
  rw [Real.cos_zero,sub_zero,abs_mul,abs_of_pos hk'] at hc
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

private theorem affineAbelLog_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (fun s => ∫ k in Ioi (0:ℝ), affineAbelLogDensity ε s k)
      (-s/(ε^2+s^2)) s := by
  rw [neg_div,← integral_abel_sin hε,← integral_neg]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := affineAbelLogDensity ε) (F' := fun s k => -(Real.exp (-ε*k) * Real.sin (s*k)))
    (bound := fun k => Real.exp (-ε*k)) (s := univ) univ_mem ?_
    (affineAbelLogDensity_integrable hε s) ?_ ?_ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0) ?_).2
  · apply Eventually.of_forall
    intro t
    have hm : Measurable (affineAbelLogDensity ε t) := by unfold affineAbelLogDensity; fun_prop
    exact hm.aestronglyMeasurable
  · have hc : Continuous (fun k : ℝ => -(Real.exp (-ε*k)*Real.sin (s*k))) := by fun_prop
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall fun k t _ => by
      rw [Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le |>.trans (by simp)
  · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with k hk t _
    have hk' : 0 < k := hk
    have hd := ((((hasDerivAt_id' t).mul_const k).cos.sub_const
      (1:ℝ)).const_mul (Real.exp (-ε*k))).div_const k
    refine hd.congr_deriv ?_
    simp only [one_mul,← mul_assoc, mul_div_cancel_right₀ _ hk'.ne',mul_neg]

/-- Exact real boundary-value logarithm for every positive regulator. -/
theorem affineAbelLog_integral {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    (∫ k in Ioi (0:ℝ), affineAbelLogDensity ε s k) =
      (Real.log (ε^2)-Real.log (ε^2+s^2))/2 := by
  let F (t : ℝ) := ∫ k in Ioi (0:ℝ), affineAbelLogDensity ε t k
  let G (t : ℝ) := (Real.log (ε^2)-Real.log (ε^2+t^2))/2
  have hG (t : ℝ) : HasDerivAt G (-t/(ε^2+t^2)) t := by
    have hpos : 0 < ε^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg t)
    have hd := ((hasDerivAt_id' t).pow 2).const_add (ε^2)
    refine ((hd.log hpos.ne').const_sub (Real.log (ε^2))).div_const 2 |>.congr_deriv ?_
    norm_num
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc 0 s) => (affineAbelLog_hasDerivAt hε t).sub (hG t))
    (f' := fun t => -t/(ε^2+t^2) - -t/(ε^2+t^2))
    (by simp)
  simp only [sub_self,intervalIntegral.integral_zero] at he
  have hF₀ : F 0 = 0 := by simp [F,affineAbelLogDensity]
  have hG₀ : G 0 = 0 := by simp [G]
  change 0 = (F s-G s)-(F 0-G 0) at he
  rw [hF₀,hG₀] at he
  change F s = G s
  linarith only [he]

end QG.Scalar.Barriers
