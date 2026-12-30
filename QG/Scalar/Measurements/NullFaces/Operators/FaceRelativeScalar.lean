import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The nonnegative mass-corrected relative kernel, on a compact integration interval. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Laboratory.RelativeVariational

def denominator (p q x : ℝ) : ℝ := q + (p - q) * x

def scalarKernel (p q x : ℝ) : ℝ := (p - q)^2 * (1 - x) / denominator p q x

def massRelative (p q : ℝ) : ℝ≥0∞ :=
  if p = 0 then ENNReal.ofReal q else
    if q = 0 then ⊤ else ENNReal.ofReal (p * Real.log (p / q) - p + q)

theorem denominator_nonneg {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ denominator p q x := by
  rw [show denominator p q x = p * x + q * (1 - x) by unfold denominator; ring]
  exact add_nonneg (mul_nonneg hp hx.1) (mul_nonneg hq (sub_nonneg.mpr hx.2))

theorem scalarKernel_nonneg {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ scalarKernel p q x :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2))
    (denominator_nonneg hp hq hx)

private def primitive (p q x : ℝ) := p * Real.log (denominator p q x) - (p - q) * x

private theorem hasDerivAt_primitive (p q x : ℝ) (h : denominator p q x ≠ 0) :
    HasDerivAt (primitive p q) (scalarKernel p q x) x := by
  have hlinear : HasDerivAt (fun y => (p - q) * y) (p - q) x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (p - q)
  have hden : HasDerivAt (denominator p q) (p - q) x := hlinear.const_add q
  have hh : HasDerivAt (primitive p q) (p * ((p - q) / denominator p q x) - (p - q)) x :=
    ((hden.log h).const_mul p).sub hlinear
  convert hh using 1
  unfold scalarKernel denominator at *
  field_simp
  ring

private theorem integral_kernel_on {p q a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, 0 < denominator p q x) :
    (∫ x in a..b, scalarKernel p q x) = primitive p q b - primitive p q a := by
  have hc : ContinuousOn (scalarKernel p q) (Icc a b) := by
    unfold scalarKernel
    exact (by fun_prop : Continuous fun x : ℝ => (p - q)^2 * (1 - x)).continuousOn.div
      (by unfold denominator; fun_prop) (fun x hx => (h x hx).ne')
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
    hasDerivAt_primitive p q x (h x (by rwa [uIcc_of_le hab] at hx)).ne') ?_
  exact hc.intervalIntegrable_of_Icc hab

private theorem lintegral_kernel_on {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ x ∈ Icc a b, 0 < denominator p q x) :
    (∫⁻ x in Ioc a b, ENNReal.ofReal (scalarKernel p q x)) =
      ENNReal.ofReal (primitive p q b - primitive p q a) := by
  have hc : ContinuousOn (scalarKernel p q) (Icc a b) := by
    unfold scalarKernel
    exact (by fun_prop : Continuous fun x : ℝ => (p - q)^2 * (1 - x)).continuousOn.div
      (by unfold denominator; fun_prop) (fun x hx => (h x hx).ne')
  rw [← integral_kernel_on hab h, intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal (hc.intervalIntegrable_of_Icc hab).1]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    scalarKernel_nonneg hp hq ⟨ha.trans hx.1.le, hx.2.trans hb⟩

theorem scalar_integral_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scalarKernel p q x)) =
      ENNReal.ofReal (p * Real.log (p / q) - p + q) := by
  rw [restrict_Ioo_eq_restrict_Ioc, lintegral_kernel_on hp.le hq.le le_rfl zero_le_one le_rfl]
  · congr 1
    simp only [primitive, denominator, mul_one, mul_zero, add_zero, sub_zero,
      show q + (p - q) = p by ring, Real.log_div hp.ne' hq.ne']
    ring
  · intro x hx
    have hform : denominator p q x = p * x + q * (1 - x) := by unfold denominator; ring
    rw [hform]
    rcases hx.1.eq_or_lt with hzero | hxpos
    · simpa [← hzero] using hq
    · exact add_pos_of_pos_of_nonneg (mul_pos hp hxpos) (mul_nonneg hq.le (sub_nonneg.mpr hx.2))

theorem scalar_integral_zero_left {q : ℝ} :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scalarKernel 0 q x)) = ENNReal.ofReal q := by
  by_cases hq : q = 0
  · simp [hq, scalarKernel]
  · trans ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal q
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      congr 1
      have hx' : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
      unfold scalarKernel denominator
      have hden : q + (0 - q) * x = q * (1 - x) := by ring
      rw [hden]
      field_simp
      ring
    · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      simp

theorem scalar_integral_zero_right {p : ℝ} (hp : 0 < p) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scalarKernel p 0 x)) = ⊤ := by
  let J : ℝ≥0∞ := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scalarKernel p 0 x)
  change J = ⊤
  by_contra hfin
  have ht : Tendsto (fun x => primitive p 0 x) (𝓝[>] (0 : ℝ)) atBot := by
    have hlin : Tendsto (fun x : ℝ => p * x) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ => p * x) := by fun_prop
        simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hx : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x > 0 := self_mem_nhdsWithin
        exact hx.mono fun x hx => mul_pos hp hx
    have hlog := (Real.tendsto_log_nhdsGT_zero.comp hlin).const_mul_atBot hp
    have hsub : Tendsto (fun x : ℝ => -(p * x)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ => -(p * x)) := by fun_prop
      simpa only [mul_zero, neg_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [primitive, denominator, sub_zero, zero_add, Function.comp_apply, ← sub_eq_add_neg]
      using hlog.atBot_add hsub
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), primitive p 0 x < primitive p 0 1 - J.toReal :=
    ht.eventually_lt_atBot _
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x < 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x > 0 := self_mem_nhdsWithin
  obtain ⟨a, hsmall, ha, ha0⟩ := (hsmall.and (hnear.and hpos)).exists
  have hle : (∫⁻ x in Ioc a 1, ENNReal.ofReal (scalarKernel p 0 x)) ≤ J := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact lintegral_mono_set (fun x hx => ⟨ha0.trans hx.1, hx.2⟩)
  rw [lintegral_kernel_on hp.le le_rfl ha0.le ha.le le_rfl] at hle
  · have hh : 0 ≤ primitive p 0 1 - primitive p 0 a := by
      linarith [ENNReal.toReal_nonneg (a := J)]
    have hreal := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_ofReal hh] at hreal
    linarith
  · intro x hx
    simpa [denominator] using mul_pos hp (ha0.trans_le hx.1)

/-- The canonical mass-corrected kernel includes the infinite support-failure edge. -/
theorem scalar_integral {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (scalarKernel p q x)) = massRelative p q := by
  rcases hp.eq_or_lt with hp0 | hp
  · simpa [← hp0, massRelative] using (scalar_integral_zero_left (q := q))
  · rcases hq.eq_or_lt with hq0 | hq
    · simpa [← hq0, massRelative, hp.ne'] using scalar_integral_zero_right hp
    · simpa [massRelative, hp.ne', hq.ne'] using scalar_integral_pos hp hq

end QG.Scalar.Laboratory.RelativeVariational
