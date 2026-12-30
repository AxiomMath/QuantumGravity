import QG.Scalar.Scattering.Collision.Angular.SubleadingAzimuth
import QG.Scalar.Scattering.Collision.Angular.SubleadingLoopAngular

/-! The reduced azimuth and polar mean for the tensor square. -/

noncomputable section

open MeasureTheory Set intervalIntegral

namespace QG.Scalar.Scattering

open private tensorAngularIntegrand tensorAngular_upper_integrable tensorAngular_reflect
  from QG.Scalar.Scattering.Collision.Angular.SubleadingLoopAngular

def subleadingTensorReduced (X z w : ℝ) : ℝ :=
  let D := 1-X^2-z^2-w^2+2*X*z*w
  (1-z^2)*(1-w^2)/8 - D + D^2 / ((1-z^2)*(1-w))

private def tensorMeanPolynomial (X z : ℝ) : ℝ :=
  (1-z^2)*(1-(X*z)^2-(1-X^2)*(1-z^2)/2)/8 - (1-X^2)*(1-z^2)/2

private theorem subleadingTensor_mean_azimuth {X z : ℝ} (hX : X ∈ Ioo (-1 : ℝ) 1)
    (hz : z ∈ Ioo (-1 : ℝ) 1) (hzX : z ≠ X) :
    (∫ θ in (0 : ℝ)..2*Real.pi,
      subleadingTensorReduced X z (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ)) /
      (2*Real.pi) = tensorMeanPolynomial X z + tensorAngularIntegrand X z := by
  let A := 1-X*z
  let B := Real.sqrt ((1-X^2)*(1-z^2))
  have hXAbs : |X| < 1 := abs_lt.mpr hX
  have hzAbs : |z| < 1 := abs_lt.mpr hz
  have hXsq : 0 < 1-X^2 := by nlinarith [mul_pos (sub_pos.mpr hX.2) (show 0 < 1+X by linarith [hX.1])]
  have hzsq : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1+z by linarith [hz.1])]
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B^2 = (1-X^2)*(1-z^2) := Real.sq_sqrt (mul_nonneg hXsq.le hzsq.le)
  have hA : 0 < A := by
    have hProd : |X*z| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg X) hzAbs.le).trans_lt hXAbs
    exact sub_pos.mpr ((le_abs_self (X*z)).trans_lt hProd)
  have hRad : A^2-B^2 = (z-X)^2 := by
    dsimp only [A]
    linear_combination -hBsq
  have hBA : |B| < A := by
    rw [abs_of_nonneg hB]
    by_contra! h
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hzX),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hB hA.le)]
  have hDen (θ : ℝ) : A - B * Real.cos θ ≠ 0 := by
    apply ne_of_gt
    exact sub_pos.mpr ((mul_le_of_le_one_right hB (Real.cos_le_one θ)).trans_lt
      (by simpa only [abs_of_nonneg hB] using hBA))
  let c₀ := (1-z^2)*(1-(X*z)^2)/8 - B^2
  let c₁ := -(1-z^2)*(X*z)*B/4
  let c₂ := B^2 - (1-z^2)*B^2/8
  let P (θ : ℝ) := c₀ + c₁ * Real.cos θ + c₂ * Real.cos θ ^ 2
  let F (θ : ℝ) := (1-z^2)⁻¹ * (B^4 * Real.sin θ ^ 4 / (A - B * Real.cos θ))
  have hReplace (θ : ℝ) :
      subleadingTensorReduced X z (X*z+B*Real.cos θ) = P θ + F θ := by
    have hD :
        1-X^2-z^2-(X*z+B*Real.cos θ)^2+2*X*z*(X*z+B*Real.cos θ) =
          B^2 * Real.sin θ ^ 2 := by
      rw [Real.sin_sq]
      linear_combination -hBsq
    have hW : 1 - (X*z+B*Real.cos θ) = A-B*Real.cos θ := by dsimp [A]; ring
    simp only [subleadingTensorReduced, hD, hW, P, F, c₀, c₁, c₂]
    have hSin4 : Real.sin θ ^ 4 = (1-Real.cos θ ^ 2)^2 := by
      rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2)^2 by ring, Real.sin_sq]
    rw [Real.sin_sq, hSin4]
    field_simp [hDen θ, hzsq.ne']
    ring
  have hP : Continuous P :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).add
      (continuous_const.mul (Real.continuous_cos.pow 2))
  have hF : Continuous F := continuous_const.mul
    ((continuous_const.mul (Real.continuous_sin.pow 4)).div
      (continuous_const.sub (continuous_const.mul Real.continuous_cos)) hDen)
  have hC₁ : IntervalIntegrable (fun θ => c₁ * Real.cos θ) volume 0 (2*Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hC₂ : IntervalIntegrable (fun θ => c₂ * Real.cos θ ^ 2) volume 0 (2*Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have hPIntegral : (∫ θ in (0 : ℝ)..2*Real.pi, P θ) / (2*Real.pi) =
      tensorMeanPolynomial X z := by
    unfold P
    rw [integral_add (intervalIntegrable_const.add hC₁) hC₂,
      integral_add intervalIntegrable_const hC₁, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, subleadingCosIntegral_twoPi, subleadingCosSqIntegral_twoPi,
      smul_eq_mul, sub_zero]
    dsimp only [tensorMeanPolynomial, c₀, c₂]
    rw [hBsq]
    field_simp [Real.pi_ne_zero]
    ring
  have hFIntegral : (∫ θ in (0 : ℝ)..2*Real.pi, F θ) / (2*Real.pi) =
      tensorAngularIntegrand X z := by
    rw [show (∫ θ in (0 : ℝ)..2*Real.pi, F θ) =
      (1-z^2)⁻¹ * ∫ θ in (0 : ℝ)..2*Real.pi,
        B^4 * Real.sin θ ^ 4 / (A - B * Real.cos θ) from intervalIntegral.integral_const_mul _ _]
    rw [mul_div_assoc, subleadingAzimuth hBA, hRad, Real.sqrt_sq_eq_abs, hBsq]
    unfold tensorAngularIntegrand
    dsimp only [A]
    rw [mul_comm, ← div_eq_mul_inv]
  have hIntegrand :
      (∫ θ in (0 : ℝ)..2*Real.pi, subleadingTensorReduced X z (X*z+B*Real.cos θ)) =
      ∫ θ in (0 : ℝ)..2*Real.pi, P θ + F θ :=
    integral_congr (fun θ _ => hReplace θ)
  change (∫ θ in (0 : ℝ)..2*Real.pi, subleadingTensorReduced X z (X*z+B*Real.cos θ)) /
    (2*Real.pi) = _
  rw [hIntegrand, integral_add (hP.intervalIntegrable _ _) (hF.intervalIntegrable _ _),
    add_div, hPIntegral, hFIntegral]

private theorem tensorMean_polynomial_integral (r : ℝ) :
    (∫ z in (-1 : ℝ)..1, tensorMeanPolynomial (1-2*r) z)/2 =
      1/15 - 7*r*(1-r)/5 := by
  let X := 1-2*r
  let c₀ := (9*X^2-7)/16
  let c₂ := (2-3*X^2)/4
  let c₄ := (3*X^2-1)/16
  have hExpand :
      (∫ z in (-1 : ℝ)..1, tensorMeanPolynomial X z) =
      ∫ z in (-1 : ℝ)..1, c₀ + c₂*z^2 + c₄*z^4 := by
    apply integral_congr
    intro z _
    dsimp only [tensorMeanPolynomial, c₀, c₂, c₄]
    ring
  have h₂ : IntervalIntegrable (fun z => c₂*z^2) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun z => c₄*z^4) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  change (∫ z in (-1 : ℝ)..1, tensorMeanPolynomial X z)/2 = _
  rw [hExpand, integral_add (intervalIntegrable_const.add h₂) h₄,
    integral_add intervalIntegrable_const h₂, intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, smul_eq_mul]
  dsimp only [c₀, c₂, c₄, X]
  ring

/-- The reduced tensor mean, including the polynomial moments and the rational
azimuthal term, equals the tensor contribution to the loop. -/
theorem subleadingTensorMean {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let X := 1-2*r
    (∫ z in (-1 : ℝ)..1, (∫ θ in (0 : ℝ)..2*Real.pi,
      subleadingTensorReduced X z (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ)) /
      (2*Real.pi))/2 = subleadingTensorSquare r := by
  let X := 1-2*r
  have hX : X ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by dsimp [X]; linarith [hr.2], by dsimp [X]; linarith [hr.1]⟩
  have hNegX : -X ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have hRational : IntervalIntegrable (tensorAngularIntegrand X) volume (-1) 1 := by
    refine IntervalIntegrable.trans ?_ (tensorAngular_upper_integrable hX)
    rw [show tensorAngularIntegrand X = fun z => tensorAngularIntegrand (-X) (-z)
      from funext (tensorAngular_reflect X), IntervalIntegrable.iff_comp_neg]
    simpa only [neg_neg] using (tensorAngular_upper_integrable hNegX).symm
  have hPoly : IntervalIntegrable (tensorMeanPolynomial X) volume (-1) 1 := by
    apply Continuous.intervalIntegrable
    unfold tensorMeanPolynomial
    fun_prop
  have hAz :
      (∫ z in (-1 : ℝ)..1, (∫ θ in (0 : ℝ)..2*Real.pi,
        subleadingTensorReduced X z (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ)) /
        (2*Real.pi)) =
      ∫ z in (-1 : ℝ)..1, tensorMeanPolynomial X z + tensorAngularIntegrand X z := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne X, volume.ae_ne (1 : ℝ)] with z hzX hz1 hz
    have hz' : z ∈ Ioc (-1 : ℝ) 1 := by simpa only [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hz
    exact subleadingTensor_mean_azimuth hX ⟨hz'.1, lt_of_le_of_ne hz'.2 hz1⟩ hzX
  change (∫ z in (-1 : ℝ)..1, (∫ θ in (0 : ℝ)..2*Real.pi,
    subleadingTensorReduced X z (X*z+Real.sqrt ((1-X^2)*(1-z^2))*Real.cos θ)) /
    (2*Real.pi))/2 = _
  rw [hAz, integral_add hPoly hRational, add_div, tensorMean_polynomial_integral, add_comm]
  exact subleadingTensorSquare_angular hr

end QG.Scalar.Scattering
