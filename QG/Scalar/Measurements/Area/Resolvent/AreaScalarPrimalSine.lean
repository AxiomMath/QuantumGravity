import QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitKernelFourier

/-! The cutoff sine transform in the ordinary scalar primal trial. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory

open private areaLogitKernel_partialFraction areaLogitKernel_spectral_summable
  from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitKernelFourier

private def rate (n : ℕ) : ℝ := Real.pi * (2 * (n : ℝ) + 1)

private theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

private theorem weight_expansion {r : ℝ} (hr : 0 < r) :
    HasSum (fun n => Real.exp (-rate n * r)) (1 / (2 * Real.sinh (Real.pi * r))) := by
  let b := Real.pi * r
  have hb : 0 < b := mul_pos Real.pi_pos hr
  have hlt : Real.exp (-2 * b) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he (n : ℕ) : Real.exp (-rate n * r) = Real.exp (-b) * Real.exp (-2 * b) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    unfold rate b
    ring
  have hv : Real.exp (-b) * (1 - Real.exp (-2*b))⁻¹ = 1 / (2 * Real.sinh b) := by
    have hrel : 2 * Real.sinh b * Real.exp (-b) = 1 - Real.exp (-2*b) := by
      rw [show 2 * Real.sinh b = Real.exp b - Real.exp (-b) by rw [Real.sinh_eq]; ring, sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show -b + -b = -2*b by ring]
    rw [← hrel]
    field_simp [(Real.sinh_pos_iff.mpr hb).ne', (Real.exp_pos (-b)).ne']
  change HasSum _ (1 / (2 * Real.sinh b))
  rw [← hv]
  simpa only [he] using ((hasSum_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left
    (Real.exp (-b)))

private theorem sine_term_integrable {a : ℝ} (ha : 0 < a) (q τ : ℝ) :
    IntegrableOn (fun r => 2 * Real.sin (q*r) * Real.exp (-a*r)) (Ioi τ) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) τ).const_mul 2).mono'
    (by fun_prop) (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
    (Real.exp_nonneg _) |>.trans_eq (by ring)

private theorem sine_term_integral {a : ℝ} (ha : 0 < a) (q τ : ℝ) :
    (∫ r in Ioi τ, 2 * Real.sin (q*r) * Real.exp (-a*r)) =
      2 * Real.exp (-a*τ) * (a * Real.sin (q*τ) + q * Real.cos (q*τ)) / (a^2 + q^2) := by
  let z : ℂ := -(a : ℂ) + (q : ℂ) * Complex.I
  have hz : z.re = -a := by simp [z, Complex.add_re, Complex.mul_re]
  have hq : z.im = q := by simp [z, Complex.add_im, Complex.mul_im]
  have hz₀ : z.re < 0 := hz.trans_lt (neg_lt_zero.mpr ha)
  have hr (r : ℝ) : (z * (r : ℂ)).re = -a*r := by simp [Complex.mul_re, hz]
  have hi (r : ℝ) : (z * (r : ℂ)).im = q*r := by simp [Complex.mul_im, hq]
  have he (r : ℝ) : 2 * Real.sin (q*r) * Real.exp (-a*r) =
      2 * (Complex.exp (z * (r : ℂ))).im := by rw [Complex.exp_im, hr, hi]; ring
  simp_rw [he]
  rw [integral_const_mul]
  have hm := integral_im (integrableOn_exp_mul_complex_Ioi hz₀ τ)
  change (∫ r in Ioi τ, (Complex.exp (z * (r : ℂ))).im) =
      (∫ r in Ioi τ, Complex.exp (z * (r : ℂ))).im at hm
  rw [hm, integral_exp_mul_complex_Ioi hz₀, Complex.div_im, Complex.neg_im,
    Complex.neg_re, Complex.exp_im, Complex.exp_re, hr, hi, hz, hq,
    Complex.normSq_apply]
  rw [hz, hq]
  ring

private theorem sine_term_integral_norm_le {a : ℝ} (ha : 0 < a)
    (q : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∫ r in Ioi τ, ‖2 * Real.sin (q*r) * Real.exp (-a*r)‖) ≤ 8 * |q| * (a^2)⁻¹ := by
  let b := -(a / 2)
  have hb : b < 0 := by dsimp [b]; linarith
  have he (r : ℝ) (hr : r ∈ Ioi τ) :
      ‖2 * Real.sin (q*r) * Real.exp (-a*r)‖ ≤ (4*|q|/a) * Real.exp (b*r) := by
    have hr' : 0 ≤ r := hτ.trans (mem_Ioi.mp hr).le
    have hlin : r ≤ 2 / a * Real.exp (a*r/2) := by
      have h := Real.add_one_le_exp (a*r/2)
      rw [show 2 / a * Real.exp (a*r/2) = (2 * Real.exp (a*r/2)) / a by ring]
      exact (le_div_iff₀ ha).mpr (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (Real.exp_pos _)]
    calc
      2 * |Real.sin (q*r)| * Real.exp (-a*r) ≤ 2 * (|q| *r) * Real.exp (-a*r) := by
        gcongr
        simpa only [abs_mul, abs_of_nonneg hr'] using Real.abs_sin_le_abs (x := q*r)
      _ ≤ 2 * (|q| * (2/a * Real.exp (a*r/2))) * Real.exp (-a*r) := by gcongr
      _ = _ := by
        rw [show b*r = a*r/2 + -a*r by dsimp [b]; ring, Real.exp_add]
        ring
  have hi := ((integrableOn_exp_mul_Ioi hb τ).const_mul (4*|q|/a))
  refine (setIntegral_mono_on (sine_term_integrable ha q τ).norm hi measurableSet_Ioi he).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi hb]
  have h1 : Real.exp (b*τ) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le hτ)
  calc
    _ = (8*|q| *(a^2)⁻¹) * Real.exp (b*τ) := by dsimp [b]; field_simp [ha.ne']; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1

private theorem inverse_rate_sq_summable : Summable (fun n => (rate n ^ 2)⁻¹) := by
  have hs := (summable_nat_add_iff (f := fun n => ((n : ℝ)^2)⁻¹) 1).2
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hs
  push_cast
  have h : (n : ℝ) + 1 ≤ rate n := by
    unfold rate
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [Real.pi_gt_three, mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) hn]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 2)

private theorem cutoff_series (q : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasSum (fun n => 2 * Real.exp (-rate n * τ) *
      (rate n * Real.sin (q*τ) + q*Real.cos (q*τ)) / (rate n ^ 2 + q^2))
      (∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r)) := by
  let F (n : ℕ) (r : ℝ) := 2 * Real.sin (q*r) * Real.exp (-rate n*r)
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Ioi τ)) :=
    sine_term_integrable (rate_pos n) q τ
  have hs : Summable (fun n => ∫ r in Ioi τ, ‖F n r‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => sine_term_integral_norm_le (rate_pos n) q hτ)
      (inverse_rate_sq_summable.mul_left (8*|q|))
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hI : (∫ r in Ioi τ, ∑' n, F n r) =
      ∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change τ < r at hr
    change (∑' n, 2 * Real.sin (q*r) * Real.exp (-rate n*r)) = _
    rw [((weight_expansion (hτ.trans_lt hr)).mul_left (2 * Real.sin (q*r))).tsum_eq]
    ring
  rw [hI] at h
  refine h.congr_fun fun n => ?_
  exact (sine_term_integral (rate_pos n) q τ).symm

private theorem inverse_sinh_integrable {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun r => (Real.sinh (Real.pi*r))⁻¹) (Ioi τ) := by
  let C := 2 / (1 - Real.exp (-2 * Real.pi * τ))
  have hc : 0 < 1 - Real.exp (-2 * Real.pi * τ) := by
    have he := Real.exp_lt_one_iff.mpr (show -2 * Real.pi * τ < 0 by
      nlinarith [mul_pos Real.pi_pos hτ])
    linarith
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr Real.pi_pos) τ).const_mul C).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change τ < r at hr
  let b := Real.pi*r
  have hb : 0 < b := mul_pos Real.pi_pos (hτ.trans hr)
  have hrel : 2 * Real.sinh b * Real.exp (-b) = 1 - Real.exp (-2 * b) := by
    rw [show 2 * Real.sinh b = Real.exp b - Real.exp (-b) by rw [Real.sinh_eq]; ring,
      sub_mul, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      show -b + -b = -2*b by ring]
  rw [show -Real.pi*r = -b by dsimp [b]; ring]
  change ‖(Real.sinh b)⁻¹‖ ≤ C * Real.exp (-b)
  rw [Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_iff₀ (Real.sinh_pos_iff.mpr hb)]
  unfold C
  rw [show 2 / (1 - Real.exp (-2 * Real.pi * τ)) * Real.exp (-b) * Real.sinh b =
      (2 * Real.sinh b * Real.exp (-b)) / (1 - Real.exp (-2 * Real.pi * τ)) by ring, hrel]
  apply (le_div_iff₀ hc).mpr
  have hx := Real.exp_le_exp.mpr (show -2*b ≤ -2*Real.pi*τ by
    dsimp [b]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hr.le)])
  linarith

private theorem sine_measurable (q : ℝ) :
    Measurable (fun r => Real.sin (q*r) / Real.sinh (Real.pi*r)) :=
  (show Measurable (fun r => Real.sin (q*r)) by fun_prop).div
    (show Measurable (fun r => Real.sinh (Real.pi*r)) by fun_prop)

private theorem sine_integrable (q : ℝ) :
    IntegrableOn (fun r => Real.sin (q*r) / Real.sinh (Real.pi*r)) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by ext r; simp]
  apply IntegrableOn.union
  · refine (integrableOn_const (C := |q| / Real.pi) (hs := measure_Ioc_lt_top.ne)).mono'
      (sine_measurable q).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp : 0 < Real.pi*r := mul_pos Real.pi_pos hr.1
    have hb : Real.pi*r ≤ Real.sinh (Real.pi*r) := Real.self_le_sinh_iff.mpr hp.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hp)]
    apply (div_le_div_iff₀ (Real.sinh_pos_iff.mpr hp) Real.pi_pos).mpr
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs) Real.pi_pos.le).trans (by
      rw [abs_mul, abs_of_pos hr.1, mul_assoc, mul_comm r]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · refine (inverse_sinh_integrable (by norm_num : (0 : ℝ) < 1)).mono'
      (sine_measurable q).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < Real.pi*r := mul_pos Real.pi_pos (zero_lt_one.trans hr)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sinh_pos_iff.mpr hp), inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (Real.sinh_pos_iff.mpr hp).le

private theorem cutoff_tendsto (q : ℝ) :
    Tendsto (fun τ => ∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in Ioi (0 : ℝ), Real.sin (q*r) / Real.sinh (Real.pi*r))) := by
  let f (r : ℝ) := Real.sin (q*r) / Real.sinh (Real.pi*r)
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hcut : (fun τ => ∫ r in Ioi τ, f r) =ᶠ[𝓝[>] (0 : ℝ)]
      fun τ => ∫ r, (Ioi τ).indicator f r ∂volume.restrict (Ioi (0 : ℝ)) := by
    filter_upwards [hev] with τ hτ
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hτ.le)]
  apply Tendsto.congr' hcut.symm
  apply tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖)
  · exact .of_forall fun _ => (sine_integrable q).aestronglyMeasurable.indicator measurableSet_Ioi
  · exact .of_forall fun τ => ae_of_all _ fun r => by by_cases h : r ∈ Ioi τ <;> simp [h]
  · exact (sine_integrable q).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_lt_nhds (show 0 < r from hr)).filter_mono nhdsWithin_le_nhds] with τ hτ
    exact (indicator_of_mem (show r ∈ Ioi τ from hτ) f).symm

private theorem series_all (p : ℝ) : Summable (fun n : ℕ => 2 / ((n : ℝ)^2 + p^2)) := by
  apply (summable_nat_add_iff (f := fun n : ℕ => 2 / ((n : ℝ)^2 + p^2)) 1).mp
  simpa only [Nat.cast_add, Nat.cast_one] using areaLogitKernel_spectral_summable p

private theorem coth_sum_total {p : ℝ} (hp : p ≠ 0) :
    p^2 * (∑' n : ℕ, 2 / ((n : ℝ)^2 + p^2)) =
      Real.pi*p*(Real.cosh (Real.pi*p)/Real.sinh (Real.pi*p)) + 1 := by
  rw [(series_all p).tsum_eq_zero_add]
  have h := areaLogitKernel_partialFraction hp
  push_cast
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  have h₀ : p^2 * (2 / p^2) = 2 := by field_simp
  rw [mul_add, h₀]
  linarith

private theorem coth_sum_odd {p : ℝ} (hp : p ≠ 0) :
    p^2 * (∑' n : ℕ, 2 / ((2 * (n : ℝ) + 1)^2 + p^2)) =
      Real.pi*p/2 * Real.tanh (Real.pi*p/2) := by
  let F (n : ℕ) := 2 / ((n : ℝ)^2 + p^2)
  have he : Summable (fun n : ℕ => F (2*n)) :=
    (series_all p).comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have ho : Summable (fun n : ℕ => F (2*n+1)) :=
    (series_all p).comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have hs := tsum_even_add_odd he ho
  have hef (n : ℕ) : F (2*n) = (1/4 : ℝ) * (2 / ((n : ℝ)^2 + (p/2)^2)) := by
    unfold F
    push_cast
    have hp' : 0 < (n : ℝ)^2 + (p/2)^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by positivity))
    rw [show (2*(n : ℝ))^2+p^2 = 4*((n : ℝ)^2+(p/2)^2) by ring]
    field_simp [hp'.ne']
  have hof (n : ℕ) : F (2*n+1) = 2 / ((2*(n : ℝ)+1)^2+p^2) := by simp [F]
  simp_rw [hef, hof, tsum_mul_left] at hs
  have htot := coth_sum_total hp
  have hhalf := coth_sum_total (show p/2 ≠ 0 by positivity)
  change p^2 * (∑' n, F n) = _ at htot
  rw [← hs, mul_add] at htot
  have heq : p^2 * ((1/4 : ℝ) * ∑' n : ℕ, 2 / ((n : ℝ)^2 + (p/2)^2)) =
      (p/2)^2 * ∑' n : ℕ, 2 / ((n : ℝ)^2 + (p/2)^2) := by ring
  rw [heq, hhalf] at htot
  let y := Real.pi*p/2
  have hy : y ≠ 0 := by unfold y; positivity
  have hsh : Real.sinh y ≠ 0 := by positivity
  have hch : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have harg : Real.pi*p = 2*y := by dsimp [y]; ring
  have hdiff : 2*y*(Real.cosh (2*y)/Real.sinh (2*y)) -
      (Real.pi*(p/2)*(Real.cosh (Real.pi*(p/2))/Real.sinh (Real.pi*(p/2)))) =
        y * Real.tanh y := by
      rw [show Real.pi*(p/2) = y by dsimp [y]; ring,
        Real.sinh_two_mul, Real.cosh_two_mul, Real.tanh_eq_sinh_div_cosh]
      field_simp [hsh, hch]
      ring
  rw [harg] at htot ⊢
  change _ = (2*y)/2 * Real.tanh ((2*y)/2)
  rw [mul_div_cancel_left₀ y (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

/-- The exact half-line sine transform used in the lower Weyl trial. -/
theorem areaScalarPrimal_sine_transform (q : ℝ) :
    (∫ r in Ioi (0 : ℝ), Real.sin (q*r) / Real.sinh (Real.pi*r)) =
      Real.tanh (q/2) / 2 := by
  by_cases hq : q = 0
  · simp [hq, Real.tanh_eq_sinh_div_cosh]
  let p := q / Real.pi
  have hp : p ≠ 0 := by unfold p; positivity
  have hq' : q = Real.pi*p := by dsimp [p]; field_simp
  have h := (cutoff_series q (τ := 0) le_rfl).tsum_eq
  simp only [mul_zero, Real.exp_zero, mul_one, Real.sin_zero, Real.cos_zero, zero_add] at h
  have he (n : ℕ) : 2 * q / (rate n ^ 2 + q^2) =
      (p / Real.pi) * (2 / ((2 * (n : ℝ) + 1)^2 + p^2)) := by
    rw [hq']
    unfold rate
    rw [show (Real.pi*(2*(n : ℝ)+1))^2 + (Real.pi*p)^2 =
        Real.pi^2*((2*(n : ℝ)+1)^2+p^2) by ring]
    have hp' : 0 < (2*(n : ℝ)+1)^2+p^2 := by positivity
    field_simp [Real.pi_ne_zero, hp'.ne']
  simp_rw [he, tsum_mul_left] at h
  rw [← h, hq']
  have hh := coth_sum_odd hp
  apply (mul_left_cancel₀ (show p^2 ≠ 0 by positivity))
  rw [show p^2 * (p / Real.pi * ∑' n : ℕ, 2 / ((2 * (n : ℝ) + 1)^2 + p^2)) =
      (p / Real.pi) * (p^2 * ∑' n : ℕ, 2 / ((2 * (n : ℝ) + 1)^2 + p^2)) by ring, hh]
  field_simp [Real.pi_ne_zero]


private theorem cutoff_term_bound {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (q : ℝ) :
    |2 * Real.exp (-a*τ) * (a*Real.sin (q*τ) + q*Real.cos (q*τ)) / (a^2+q^2)| ≤
      τ * Real.exp (-a*τ) + 2*|q| / (a^2+q^2) := by
  let w := Real.exp (-a*τ)
  let d := a^2+q^2
  have hd : 0 < d := by unfold d; positivity
  have hw : 0 < w := Real.exp_pos _
  have hw' : w ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos ha hτ])
  have hs : |Real.sin (q*τ)| ≤ |q| * τ := by
    simpa only [abs_mul, abs_of_pos hτ] using Real.abs_sin_le_abs (x := q*τ)
  have hc : |q * Real.cos (q*τ)| ≤ |q| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hs' : |a*Real.sin (q*τ)| ≤ a*|q| * τ := by
    rw [abs_mul, abs_of_pos ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left hs ha.le
  have hprod : 2*a*|q| ≤ d := by unfold d; nlinarith [sq_nonneg (a - |q|), sq_abs q]
  have hA : 2*w*(a*|q| * τ) ≤ τ*w*d := by
    convert mul_le_mul_of_nonneg_left hprod (show 0 ≤ τ*w by positivity) using 1 ; ring
  have hB : 2*w*|q| ≤ 2*|q| := by
    convert mul_le_mul_of_nonneg_left hw' (show 0 ≤ 2*|q| by positivity) using 1 <;> ring
  change |2*w*(a*Real.sin (q*τ) + q*Real.cos (q*τ))/d| ≤ τ*w + 2*|q|/d
  rw [abs_div, abs_mul, abs_of_pos (show 0 < 2*w by positivity), abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ 2*w*(a*|q| * τ + |q|) := mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add hs' hc)) (by positivity)
    _ ≤ τ*w*d + 2*|q| := by linarith
    _ = _ := by field_simp [hd.ne']

/-- The cutoff Fourier integral is uniformly bounded in cutoff and frequency. -/
theorem areaScalarPrimal_sine_cutoff_bound {τ : ℝ} (hτ : 0 < τ) (q : ℝ) :
    |∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r)| ≤ 1 := by
  let a (n : ℕ) := 2 * Real.exp (-rate n * τ) *
      (rate n * Real.sin (q*τ) + q*Real.cos (q*τ)) / (rate n ^ 2 + q^2)
  let b (n : ℕ) := τ * Real.exp (-rate n * τ) + 2*|q| / (rate n ^ 2 + q^2)
  have ha : HasSum a (∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r)) :=
    cutoff_series q hτ.le
  have h0 := cutoff_series |q| (τ := 0) le_rfl
  simp only [mul_zero, Real.exp_zero, mul_one, Real.sin_zero, Real.cos_zero, zero_add, sq_abs] at h0
  rw [areaScalarPrimal_sine_transform] at h0
  have hb : HasSum b (τ * (1 / (2 * Real.sinh (Real.pi*τ))) + Real.tanh (|q|/2)/2) :=
    ((weight_expansion hτ).mul_left τ).add h0
  have hab (n : ℕ) : ‖a n‖ ≤ b n := cutoff_term_bound (rate_pos n) hτ q
  have hnorm : Summable (fun n => ‖a n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hab hb.summable
  rw [← ha.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hab hb.summable).trans ?_)
  rw [hb.tsum_eq]
  have hh : 0 < Real.sinh (Real.pi*τ) := by positivity
  have hbound : τ * (1 / (2 * Real.sinh (Real.pi*τ))) ≤ 1 / 2 := by
    rw [mul_one_div]
    have hp : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h1 : τ ≤ Real.pi*τ := by simpa using mul_le_mul_of_nonneg_right hp hτ.le
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by
      linarith [h1.trans (Real.self_le_sinh_iff.mpr (show 0 ≤ Real.pi*τ by positivity))])
  linarith [Real.tanh_lt_one (|q|/2)]

/-- The limit uses the positive cutoff filter. -/
theorem areaScalarPrimal_sine_cutoff_tendsto (q : ℝ) :
    Tendsto (fun τ => ∫ r in Ioi τ, Real.sin (q*r) / Real.sinh (Real.pi*r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.tanh (q/2)/2)) := by
  rw [← areaScalarPrimal_sine_transform]
  exact cutoff_tendsto q

end QG.Scalar.Laboratory
