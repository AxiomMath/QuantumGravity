import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A whole-line estimate for the exact radial half-energy difference quotient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace QG.Scalar.Laboratory

private theorem squareAverage {g : ℝ → ℝ} (hg : Measurable g)
    (hsq : IntegrableOn (fun t => g t ^ 2) (Ioc 0 1)) :
    (∫ t in Ioc (0 : ℝ) 1, g t)^2 ≤ ∫ t in Ioc (0 : ℝ) 1, g t ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hm : μ univ = 1 := by simp [μ, Real.volume_Ioc]
  have h₁ : Integrable g μ :=
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hsq).integrable (by norm_num)
  let m := ∫ t, g t ∂μ
  have hm₀ : Integrable (fun _ : ℝ => m ^ 2) μ := integrable_const _
  have hlin : Integrable (fun t => 2*m*g t) μ := h₁.const_mul _
  have h := integral_nonneg (μ := μ) (f := fun t => (g t - m)^2)
    (fun t => sq_nonneg (g t - m))
  have he : (fun t => (g t - m)^2) = (fun t => (g t^2 - 2*m*g t) + m^2) := by
    funext t
    ring
  rw [he] at h
  have hsplit : (∫ t, g t ^ 2 - 2*m*g t + m^2 ∂μ) =
      (∫ t, g t ^ 2 - 2*m*g t ∂μ) + ∫ _ : ℝ, m^2 ∂μ :=
    integral_add (hsq.sub hlin) hm₀
  rw [hsplit, integral_sub hsq hlin, integral_const_mul,
    integral_const, Measure.real, hm, ENNReal.toReal_one, one_smul] at h
  change 0 ≤ (∫ t, g t ^ 2 ∂μ) - 2*m*m + m^2 at h
  change m^2 ≤ (∫ t, g t ^ 2 ∂μ)
  nlinarith

private theorem differenceQuotient_eq_average (f g : ℝ → ℝ)
    (hPrimitive : ∀ x y, ∫ t in x..y, g t = f y - f x) {x h : ℝ} (hh : h ≠ 0) :
    (f (x+h) - f x) / h = ∫ a in Ioc (0 : ℝ) 1, g (x+h*a) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← hPrimitive, div_eq_iff hh, mul_comm]
  simpa only [mul_zero, mul_one, add_zero] using
    (intervalIntegral.mul_integral_comp_add_mul (f := g) (a := 0) (b := 1) h x).symm

private theorem averageSquare_lintegral (g : ℝ → ℝ) (hg : Measurable g) (h : ℝ) :
    (∫⁻ x : ℝ, ∫⁻ a in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x+h*a)^2)) =
      ∫⁻ x : ℝ, ENNReal.ofReal (g x^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hm : μ univ = 1 := by simp [μ, Real.volume_Ioc]
  change (∫⁻ x : ℝ, ∫⁻ a, ENNReal.ofReal (g (x+h*a)^2) ∂μ) = _
  rw [lintegral_lintegral_swap
    ((hg.comp ((measurable_fst.add (measurable_const.mul measurable_snd)) :
      Measurable (fun p : ℝ × ℝ => p.1+h*p.2))).pow_const 2).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_add_right_eq_self (fun x : ℝ => ENNReal.ofReal (g x^2))]
  rw [lintegral_const, hm, mul_one]

private theorem differenceQuotient_integral_le (f g : ℝ → ℝ)
    (hg : Measurable g) (hgsq : Integrable (fun t => g t ^ 2))
    (hPrimitive : ∀ x y, ∫ t in x..y, g t = f y - f x) (h : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (((f (x+h)-f x)/h)^2)) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (g x ^ 2) := by
  by_cases hh : h = 0
  · simp [hh]
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ a in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x+h*a)^2) := by
      apply lintegral_mono
      intro x
      have hi : IntegrableOn (fun a => g (x+h*a)^2) (Ioc (0 : ℝ) 1) := by
        have hcomp : Integrable (fun a => g (h*a+x)^2) :=
          (hgsq.comp_mul_left' hh).comp_add_right (x/h) |>.congr
            (Eventually.of_forall fun a => by
              change g (h*(a+x/h))^2 = g (h*a+x)^2
              rw [mul_add, mul_div_cancel₀ _ hh])
        simpa only [add_comm x] using hcomp.integrableOn
      change ENNReal.ofReal (((f (x+h)-f x)/h)^2) ≤
        ∫⁻ a in Ioc (0 : ℝ) 1, ENNReal.ofReal (g (x+h*a)^2)
      rw [differenceQuotient_eq_average f g hPrimitive hh, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall fun a => sq_nonneg (g (x+h*a)))]
      exact ENNReal.ofReal_le_ofReal (squareAverage
        (hg.comp (measurable_const.add (measurable_const.mul measurable_id))) hi)
    _ = _ := averageSquare_lintegral g hg h

private theorem differenceQuotient_tail (f : ℝ → ℝ) (hf : Measurable f) (h : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (((f (x+h)-f x)/h)^2)) ≤
      ENNReal.ofReal (4/h^2) * ∫⁻ x : ℝ, ENNReal.ofReal (f x^2) := by
  calc
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2/h^2 * (f (x+h)^2 + f x^2)) := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      rw [div_pow, ← mul_div_right_comm]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (f (x+h) + f x)]) (sq_nonneg h)
    _ = _ := by
      have he (x : ℝ) :
          ENNReal.ofReal (2/h^2 * (f (x+h)^2 + f x^2)) =
            ENNReal.ofReal (2/h^2) * (ENNReal.ofReal (f (x+h)^2) + ENNReal.ofReal (f x^2)) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      simp_rw [he]
      have hf₁ : Measurable (fun x => ENNReal.ofReal (f x^2)) :=
        (hf.pow_const 2).ennreal_ofReal
      have hm : Measurable (fun x : ℝ => ENNReal.ofReal (f (x+h)^2)) :=
        hf₁.comp (measurable_id.add measurable_const)
      change (∫⁻ x, ENNReal.ofReal (2/h^2) *
        ((fun x : ℝ => ENNReal.ofReal (f (x+h)^2)) + fun x => ENNReal.ofReal (f x^2)) x) = _
      rw [lintegral_const_mul _ (hm.add hf₁)]
      simp only [Pi.add_apply]
      rw [lintegral_add_left hm,
        lintegral_add_right_eq_self (fun x : ℝ => ENNReal.ofReal (f x^2)), mul_add, ← add_mul]
      congr 1
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]
      norm_num

/-- Lebesgue half-energy of a whole-line primitive, bounded by its ordinary
square energy and that of the derivative. The outer factor is a fixed
integrable kernel and is independent of the primitive. -/
theorem radialHalf_integral_le (f g : ℝ → ℝ) (hf : Measurable f)
    (hg : Measurable g) (hgsq : Integrable (fun t => g t^2))
    (hPrimitive : ∀ x y, ∫ t in x..y, g t = f y - f x) :
    let μ : Measure ℝ := volume
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((f p.1-f p.2)/(p.1-p.2))^2) ∂μ.prod μ) ≤
      (2 * (∫⁻ x : ℝ, ENNReal.ofReal (g x^2)) + 8 * (∫⁻ x : ℝ, ENNReal.ofReal (f x^2))) *
        ∫⁻ h : ℝ, ENNReal.ofReal ((1+h^2)⁻¹) := by
  let μ : Measure ℝ := volume
  let q (p : ℝ × ℝ) := ENNReal.ofReal (((f p.1-f p.2)/(p.1-p.2))^2)
  let Q (h : ℝ) := ∫⁻ x : ℝ, ENNReal.ofReal (((f (x+h)-f x)/h)^2)
  let A := ∫⁻ x : ℝ, ENNReal.ofReal (g x^2)
  let B := ∫⁻ x : ℝ, ENNReal.ofReal (f x^2)
  let k (h : ℝ) := ENNReal.ofReal ((1+h^2)⁻¹)
  have hq : Measurable q := (((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal)
  have hS := measurePreserving_prod_add_swap μ μ
  have hEq : (∫⁻ p, q p ∂μ.prod μ) = ∫⁻ h, Q h ∂μ := by
    calc
      _ = ∫⁻ p : ℝ × ℝ, (q ∘ fun z : ℝ × ℝ => (z.2,z.2+z.1)) p ∂μ.prod μ :=
        (hS.lintegral_comp hq).symm
      _ = _ := ?_
    rw [lintegral_prod _ (hq.comp hS.measurable).aemeasurable]
    refine lintegral_congr fun h => lintegral_congr fun x => ?_
    change ENNReal.ofReal (((f x-f (x+h))/(x-(x+h)))^2) =
      ENNReal.ofReal (((f (x+h)-f x)/h)^2)
    rw [show x-(x+h) = -h by ring, ← neg_sub, neg_div_neg_eq]
  change (∫⁻ p, q p ∂μ.prod μ) ≤ (2*A + 8*B) * ∫⁻ h, k h ∂μ
  rw [hEq, ← lintegral_const_mul _ (show Measurable k from by unfold k; fun_prop)]
  apply lintegral_mono
  intro h
  change Q h ≤ (2*A + 8*B) * k h
  have hk : 0 < 1+h^2 := by positivity
  by_cases hn : h^2 ≤ 1
  · have htwo : 1 ≤ (2 : ℝ≥0∞) * k h := by
      change 1 ≤ 2 * ENNReal.ofReal ((1+h^2)⁻¹)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hk).mpr (by linarith)
    calc
      Q h ≤ A := differenceQuotient_integral_le f g hg hgsq hPrimitive h
      _ ≤ A * (2*k h) := le_mul_of_one_le_right' htwo
      _ = (2*A) * k h := by ac_rfl
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right bot_le
  · have ht : ENNReal.ofReal (4/h^2) ≤ 8 * k h := by
      change _ ≤ 8 * ENNReal.ofReal ((1+h^2)⁻¹)
      rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith [lt_of_not_ge hn]) hk]
      linarith [lt_of_not_ge hn]
    calc
      Q h ≤ ENNReal.ofReal (4/h^2) * B := differenceQuotient_tail f hf h
      _ ≤ (8*k h) * B := mul_le_mul_of_nonneg_right ht bot_le
      _ = (8*B) * k h := by ac_rfl
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left bot_le

private theorem radialPrimitive {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hAC : AbsolutelyContinuousOnInterval f 0 b)
    (hsupp : ∀ x ∉ Ioo 0 b, f x = 0) :
    ∀ x y, ∫ t in x..y, (Ioo 0 b).indicator (deriv f) t = f y - f x := by
  let g := (Ioo 0 b).indicator (deriv f)
  have hi : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact hAC.intervalIntegrable_deriv.1.mono_set Ioo_subset_Ioc_self
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : ∫ a in (0 : ℝ)..t, g a = f t := by
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc 0 b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hb.le]
      exact Icc_subset_Icc le_rfl ht.2
    have h₀ := hsupp 0 (by simp)
    have he : (∫ a in (0:ℝ)..t, deriv f a) = f t := by
      simpa only [h₀, sub_zero] using (hAC.mono hsub).integral_deriv_eq_sub
    rw [← he]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro a ha
    exact indicator_of_mem (s := Ioo (0:ℝ) b) ⟨ha.1, ha.2.trans_le ht.2⟩ _
  have hzero (a t : ℝ) (hat : a ≤ t) (hs : Disjoint (Ioo a t) (Ioo 0 b)) :
      (∫ r in a..t, g r) = 0 := by
    rw [← intervalIntegral.integral_zero]
    exact intervalIntegral.integral_congr_Ioo_of_le hat
      (fun r hr => indicator_of_notMem (fun h => disjoint_left.mp hs hr h) _)
  have hbase (t : ℝ) : ∫ a in (0 : ℝ)..t, g a = f t := by
    by_cases ht₀ : t < 0
    · have hs : Disjoint (Ioo t 0) (Ioo 0 b) :=
        disjoint_left.mpr (fun _ h h' => h.2.not_gt h'.1)
      rw [show (∫ a in (0:ℝ)..t, g a) = -(∫ a in t..0, g a) from
        intervalIntegral.integral_symm t 0, hzero t 0 ht₀.le hs, neg_zero,
        hsupp t (fun ht => ht₀.not_gt ht.1)]
    · by_cases htb : t ≤ b
      · exact hin t ⟨le_of_not_gt ht₀, htb⟩
      · have hbt := le_of_not_ge htb
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable (a := (0:ℝ)) (b := b)) (hi.intervalIntegrable (a := b) (b := t)),
          hin b ⟨hb.le, le_rfl⟩, hzero b t hbt, add_zero,
          hsupp b (by simp), hsupp t (fun ht => htb ht.2.le)]
        exact disjoint_left.mpr (fun _ h h' => h.1.not_gt h'.2)
  intro x y
  change (∫ t in x..y, g t) = _
  rw [← hbase y, ← hbase x, ← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := (0:ℝ)) (b := x)) (hi.intervalIntegrable (a := x) (b := y))]
  abel

private theorem radialPoincare {f g : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hg : Measurable g) (hsq : Integrable (fun t => g t^2))
    (hsupp : ∀ x ∉ Ioo 0 b, f x = 0)
    (hPrimitive : ∀ x y, ∫ t in x..y, g t = f y - f x) :
    (∫⁻ t : ℝ, ENNReal.ofReal (f t^2)) ≤
      ENNReal.ofReal (b^2) * ∫⁻ t : ℝ, ENNReal.ofReal (g t^2) := by
  let B := ∫ t : ℝ, g t^2
  have hB : 0 ≤ B := integral_nonneg (fun t => sq_nonneg (g t))
  have hpoint (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) b) : f t^2 ≤ b * B := by
    have ht₀ : 0 < t := ht.1
    have hi : IntegrableOn (fun a => g (t*a)^2) (Ioc (0 : ℝ) 1) :=
      (hsq.comp_mul_left' ht₀.ne').integrableOn
    have h := squareAverage (g := fun a => g (t*a))
      (hg.comp (measurable_const.mul measurable_id)) hi
    have ha := differenceQuotient_eq_average f g hPrimitive (x := 0) ht₀.ne'
    simp only [zero_add, hsupp 0 (by simp), sub_zero] at ha
    have hscale :
        (∫ a in Ioc (0 : ℝ) 1, g (t*a)^2) = t⁻¹ * ∫ a in (0 : ℝ)..t, g a^2 := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
          (fun a => g a^2) ht₀.ne'
    rw [← ha, hscale, div_pow] at h
    have ht₂ : 0 < t^2 := sq_pos_of_pos ht₀
    have h' := (div_le_iff₀ ht₂).mp h
    have he : t⁻¹ * (∫ a in (0:ℝ)..t, g a^2) * t^2 =
        t * (∫ a in (0:ℝ)..t, g a^2) := by
      field_simp
    rw [he] at h'
    have hI : (∫ a in (0 : ℝ)..t, g a^2) ≤ B := by
      rw [intervalIntegral.integral_of_le ht₀.le]
      exact setIntegral_le_integral hsq (Eventually.of_forall fun a => sq_nonneg (g a))
    exact (h'.trans (mul_le_mul_of_nonneg_left hI ht₀.le)).trans
      (mul_le_mul_of_nonneg_right ht.2.le hB)
  calc
    _ ≤ ∫⁻ t : ℝ, (Ioo (0 : ℝ) b).indicator (fun _ => ENNReal.ofReal (b*B)) t := by
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) b
      · rw [indicator_of_mem ht]; exact ENNReal.ofReal_le_ofReal (hpoint t ht)
      · simp [indicator_of_notMem ht, hsupp t ht]
    _ = _ := by
      have hIntegral : ENNReal.ofReal B = ∫⁻ t : ℝ, ENNReal.ofReal (g t^2) :=
        ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun a => sq_nonneg (g a))
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← hIntegral, ← ENNReal.ofReal_mul (mul_nonneg hb.le hB), ← ENNReal.ofReal_mul (sq_nonneg b)]
      congr 1
      ring


/-- The zero-extended radial function has its whole-line half-energy bounded
by its Dirichlet integral on the original interval. The same finite constant
applies to every angular component. -/
theorem radialHalf_le_dirichlet {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : Measurable f) (hAC : AbsolutelyContinuousOnInterval f 0 b)
    (hsupp : ∀ x ∉ Ioo 0 b, f x = 0)
    (hfin : (∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (deriv f t ^ 2)) < ⊤) :
    let μ : Measure ℝ := volume
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (((f p.1-f p.2)/(p.1-p.2))^2) ∂μ.prod μ) ≤
      ((2 + 8 * ENNReal.ofReal (b^2)) * ∫⁻ h : ℝ, ENNReal.ofReal ((1+h^2)⁻¹)) *
        ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (deriv f t ^ 2) := by
  let g := (Ioo 0 b).indicator (deriv f)
  have hg : Measurable g := (measurable_deriv _).indicator measurableSet_Ioo
  have hD :
      (∫⁻ t : ℝ, ENNReal.ofReal (g t^2)) =
        ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (deriv f t ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (0:ℝ) b
    · simp [g, indicator_of_mem ht]
    · simp [g, indicator_of_notMem ht]
  have hgsq : Integrable (fun t => g t^2) := by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => sq_nonneg (g t)), hD]
    exact hfin
  have hPrimitive := radialPrimitive hb hAC hsupp
  have hP := radialPoincare hb hg hgsq hsupp hPrimitive
  have h := radialHalf_integral_le f g hf hg hgsq hPrimitive
  refine h.trans ?_
  rw [← hD]
  calc
    _ ≤ (2 * (∫⁻ t : ℝ, ENNReal.ofReal (g t^2)) +
        8 * (ENNReal.ofReal (b^2) * ∫⁻ t : ℝ, ENNReal.ofReal (g t^2))) *
        ∫⁻ h : ℝ, ENNReal.ofReal ((1+h^2)⁻¹) := by gcongr
    _ = _ := by rw [← mul_assoc, ← add_mul]; ac_rfl

end QG.Scalar.Laboratory
