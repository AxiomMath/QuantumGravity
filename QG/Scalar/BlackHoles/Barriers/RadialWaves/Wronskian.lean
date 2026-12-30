import QG.Scalar.BlackHoles.Barriers.Apertures.EvanescentEnergy
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The normalized Wronskian identifies both coefficients at infinity.
A right trial wave costs one integrated residual against the true left wave. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

open Set

def waveBracket (f g : Wave) (x : ℝ) : ℂ :=
  deriv f x * g x - f x * deriv g x

def planeField (z : ℝ) (a b : ℂ) (x : ℝ) :=
  a * cis (z * x) + b * cis (-z * x)

def planeVelocity (z : ℝ) (a b : ℂ) (x : ℝ) :=
  Complex.I * z * (a * cis (z * x) - b * cis (-z * x))

theorem planeField_deriv (z x : ℝ) (a b : ℂ) :
    HasDerivAt (planeField z a b) (planeVelocity z a b x) x := by
  convert ((hasDerivAt_cis z x).const_mul a).add ((hasDerivAt_cis (-z) x).const_mul b) using 1
  · rfl
  · unfold planeVelocity
    push_cast
    ring

private theorem bounded_carrier (D : Filter ℝ) (z : ℝ) (a b : ℂ) :
    IsBoundedUnder (· ≤ ·) D (norm ∘ planeField z a b) := by
  refine isBoundedUnder_of ⟨‖a‖ + ‖b‖, fun x => ?_⟩
  exact (norm_add_le _ _).trans (by simp [norm_cis])

private theorem bounded_velocity (D : Filter ℝ) (z : ℝ) (a b : ℂ) :
    IsBoundedUnder (· ≤ ·) D (norm ∘ planeVelocity z a b) := by
  refine isBoundedUnder_of ⟨‖Complex.I * z‖ * (‖a‖ + ‖b‖), fun x => ?_⟩
  rw [Function.comp_apply, planeVelocity, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by simp [norm_cis]))
    (norm_nonneg _)

private theorem perturb_product {f g v w : Wave} {D : Filter ℝ}
    (hf : Tendsto (fun x => f x - v x) D (𝓝 0))
    (hg : Tendsto (fun x => g x - w x) D (𝓝 0))
    (hv : IsBoundedUnder (· ≤ ·) D (norm ∘ v))
    (hw : IsBoundedUnder (· ≤ ·) D (norm ∘ w)) :
    Tendsto (fun x => f x * g x - v x * w x) D (𝓝 0) := by
  have h := ((hf.zero_mul_isBoundedUnder_le hw).add
    (isBoundedUnder_le_mul_tendsto_zero hv hg)).add (hf.mul hg)
  simp only [mul_zero, add_zero] at h
  exact h.congr' (.of_forall fun _ => by ring)

private theorem carrier_limits {D : Filter ℝ} {z : ℝ} {f : Wave} {a b : ℂ}
    (hf : ∀ᶠ x in D, DifferentiableAt ℝ f x) (h : asymptote f z D a b) :
    Tendsto (fun x => f x - planeField z a b x) D (𝓝 0) ∧
    Tendsto (fun x => deriv f x - planeVelocity z a b x) D (𝓝 0) := by
  unfold asymptote at h
  simp only [sub_sub] at h
  exact ⟨h.1, h.2.congr' (hf.mono fun x hx =>
    (hx.hasDerivAt.sub (planeField_deriv z x a b)).deriv)⟩

theorem waveBracket_limit {D : Filter ℝ} {z : ℝ} {f g : Wave} {a b c d : ℂ}
    (hf : ∀ᶠ x in D, DifferentiableAt ℝ f x) (hg : ∀ᶠ x in D, DifferentiableAt ℝ g x)
    (hf' : asymptote f z D a b) (hg' : asymptote g z D c d) :
    Tendsto (waveBracket f g) D (𝓝 (2 * Complex.I * z * (a * d - b * c))) := by
  obtain ⟨h₁, h₂⟩ := carrier_limits hf hf'
  obtain ⟨h₃, h₄⟩ := carrier_limits hg hg'
  have hp := perturb_product h₂ h₃ (bounded_velocity D z a b) (bounded_carrier D z c d)
  have hq := perturb_product h₁ h₄ (bounded_carrier D z a b) (bounded_velocity D z c d)
  have ht := (hp.sub hq).add (tendsto_const_nhds (x := 2 * Complex.I * z * (a * d - b * c)))
  simp only [sub_zero, zero_add] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  have he : cis (z*x) * cis (-z*x) = 1 := by
    rw [cis, cis, ← Complex.exp_add]
    push_cast
    rw [show Complex.I * (↑z * ↑x) + Complex.I * (-↑z * ↑x) = 0 by ring, Complex.exp_zero]
  unfold planeField planeVelocity waveBracket
  linear_combination -2 * Complex.I * (z : ℂ) * (a * d - b * c) * he

/-- A local identity, also valid on a single continuation step. -/
theorem waveBracket_deriv {f g : Wave} {x : ℝ} {K E : ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hff : HasDerivAt (deriv f) (K * f x) x)
    (hgg : HasDerivAt (deriv g) (K * g x + E) x) :
    HasDerivAt (waveBracket f g) (-(f x * E)) x := by
  convert (hff.mul hg.hasDerivAt).sub (hf.hasDerivAt.mul hgg) using 1
  · rfl
  · ring

theorem waveBracket_error {k : ℝ} {V : ℝ → ℝ} {f g : Wave} {a b : ℂ}
    {x M : ℝ} (hk : 0 < k) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : ∀ u, -iteratedDeriv 2 f u + V u * f u = (k : ℂ)^2 * f u)
    (hout : asymptote f k atTop a b) (hin : asymptote g k atTop 0 1)
    (hb : ∀ y ∈ Ici x, ‖f y‖ ≤ M) {E : Wave}
    (hr : ∀ y ∈ Ici x, E y = deriv (deriv g) y - ((V y : ℂ) - (k : ℂ)^2) * g y)
    (hi : IntegrableOn E (Ioi x)) :
    ‖waveBracket f g x / (2 * Complex.I * k) - a‖ ≤
      M * (∫ y in Ioi x, ‖E y‖) / (2 * k) := by
  have hf' := hf.differentiable (by decide)
  have hg' := hg.differentiable (by decide)
  have hlim := waveBracket_limit (.of_forall hf') (.of_forall hg') hout hin
  simp only [mul_one, mul_zero, sub_zero] at hlim
  have hd (y : ℝ) (hy : y ∈ Ici x) :
      HasDerivAt (waveBracket f g) (-(f y * E y)) y := by
    refine waveBracket_deriv (hf' y) (hg' y) (hasDerivAt_jost_deriv hf he y) ?_
    rw [hr y hy, add_sub_cancel]
    exact ((hg.deriv' (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have hle : ∀ᵐ y ∂volume.restrict (Ioi x), ‖-(f y * E y)‖ ≤ M * ‖E y‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_neg, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb y (Ioi_subset_Ici_self hy)) (norm_nonneg _)
  have hint : IntegrableOn (fun y => -(f y * E y)) (Ioi x) :=
    (hi.norm.const_mul M).mono' (hf.continuous.aestronglyMeasurable.mul hi.1).neg hle
  have hm := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have hn : ‖2 * Complex.I * (k : ℂ) * a - waveBracket f g x‖ ≤ M * ∫ y in Ioi x, ‖E y‖ := by
    rw [← hm, ← integral_const_mul]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hint.norm (hi.norm.const_mul M) hle)
  have hnz : 2 * Complex.I * (k : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hk.ne')
  rw [div_sub' hnz, norm_div, norm_sub_rev, norm_mul, norm_mul, Complex.norm_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg hk.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right hn (by positivity)

end QG.Scalar.Barriers
