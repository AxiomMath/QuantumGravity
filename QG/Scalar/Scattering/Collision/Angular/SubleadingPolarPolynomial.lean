import QG.Scalar.Scattering.Collision.Angular.SubleadingAzimuth

/-! Polynomial terms of the scalar square in polar coordinates. -/

noncomputable section

open MeasureTheory Set intervalIntegral

namespace QG.Scalar.Scattering

/-- The regular polynomial in the scalar square, written in the polar coordinate. -/
def subleadingPolynomial (z : ℝ) : ℝ := (1 - z^2) / 4 - 2

private def subleadingPolarWeight (z : ℝ) : ℝ := (1 - z^2) / 4

private theorem subleadingPolar_integral_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z in a..b, f z + g z) = (∫ z in a..b, f z) + ∫ z in a..b, g z :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private theorem subleadingPolar_affineCos (A B g : ℝ) :
    (∫ θ in (0 : ℝ)..2*Real.pi, g * subleadingPolynomial (A + B * Real.cos θ)) /
      (2*Real.pi) = g * (subleadingPolynomial A - B^2/8) := by
  let a := g * subleadingPolynomial A
  let b := -(g * A * B) / 2
  let c := -(g * B^2) / 4
  have hExpand (θ : ℝ) : g * subleadingPolynomial (A + B * Real.cos θ) =
      a + (b * Real.cos θ + c * Real.cos θ ^ 2) := by
    dsimp only [a, b, c, subleadingPolynomial]
    ring
  have hb : Continuous (fun θ => b * Real.cos θ) := by fun_prop
  have hc : Continuous (fun θ => c * Real.cos θ ^ 2) := by fun_prop
  simp_rw [hExpand]
  change (∫ θ in (0 : ℝ)..2*Real.pi, (fun _ : ℝ => a) θ +
    ((fun θ => b * Real.cos θ) + fun θ => c * Real.cos θ ^ 2) θ) / (2*Real.pi) = _
  rw [subleadingPolar_integral_add continuous_const (hb.add hc)]
  change ((∫ _ in (0 : ℝ)..2*Real.pi, a) +
    (∫ θ in (0 : ℝ)..2*Real.pi, b * Real.cos θ + c * Real.cos θ ^ 2)) / (2*Real.pi) = _
  rw [subleadingPolar_integral_add hb hc,
    intervalIntegral.integral_const_mul b Real.cos,
    intervalIntegral.integral_const_mul c (fun θ => Real.cos θ ^ 2),
    subleadingCosIntegral_twoPi, subleadingCosSqIntegral_twoPi, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_zero, zero_add, a, c]
  field_simp [Real.pi_ne_zero]
  ring

private theorem subleadingPolar_azimuth {r z : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) (g : ℝ) :
    let X := 1 - 2*r
    let d := r*(1-r)
    let w (θ : ℝ) := X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ
    (∫ θ in (0 : ℝ)..2*Real.pi, g * subleadingPolynomial (w θ)) / (2*Real.pi) =
      g * (subleadingPolynomial X + (1-6*d) * subleadingPolarWeight z) := by
  let X := 1 - 2*r
  let d := r*(1-r)
  have hD : 0 ≤ d := mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)
  have hX : 0 ≤ 1-X^2 := by
    dsimp only [X]
    nlinarith only [show 0 ≤ r*(1-r) from hD]
  have hZ : 0 ≤ 1-z^2 := by
    have hL : 0 ≤ 1+z := by linarith [hz.1]
    nlinarith only [mul_nonneg hL (sub_nonneg.mpr hz.2)]
  change (∫ θ in (0 : ℝ)..2*Real.pi,
    g * subleadingPolynomial (X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ)) / (2*Real.pi) =
      g * (subleadingPolynomial X + (1-6*d) * subleadingPolarWeight z)
  rw [subleadingPolar_affineCos, Real.sq_sqrt (mul_nonneg hX hZ)]
  dsimp only [subleadingPolynomial, subleadingPolarWeight, X, d]
  ring

-- The first two normalized moments of the polar weight are 1/6 and 1/30.
private theorem subleadingPolar_integral_moments (A B C : ℝ) :
    (∫ z in (-1 : ℝ)..1, A + B * subleadingPolarWeight z + C * (subleadingPolarWeight z)^2) =
      2*A + B/3 + C/15 := by
  let F (z : ℝ) :=
    A*z + B*((z - z^3/3)/4) + C*((z - 2*z^3/3 + z^5/5)/16)
  have hDeriv (z : ℝ) :
      HasDerivAt F (A + B * subleadingPolarWeight z + C * (subleadingPolarWeight z)^2) z := by
    have h := hasDerivAt_id z
    have h₀ := h.const_mul A
    have h₁ := ((h.sub ((h.pow 3).div_const 3)).div_const 4).const_mul B
    have h₂ := (((h.sub (((h.pow 3).const_mul 2).div_const 3)).add
      ((h.pow 5).div_const 5)).div_const 16).const_mul C
    convert (h₀.add h₁).add h₂ using 1
    · rfl
    · dsimp [id, subleadingPolarWeight]
      ring
  have hCont : Continuous (fun z => A + B * subleadingPolarWeight z + C * (subleadingPolarWeight z)^2) := by
    unfold subleadingPolarWeight
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => hDeriv z) (hCont.intervalIntegrable _ _)]
  dsimp only [F]
  ring

/-- The normalized polar integral of the product of the two regular polynomials. -/
theorem subleadingPolarPolynomial_square {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let X := 1-2*r
    let d := r*(1-r)
    let w (z θ : ℝ) := X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ
    (∫ z in (-1 : ℝ)..1,
      (∫ θ in (0 : ℝ)..2*Real.pi, subleadingPolynomial z * subleadingPolynomial (w z θ)) /
        (2*Real.pi)) / 2 = (101-d)/30 := by
  let X := 1-2*r
  let d := r*(1-r)
  let w (z θ : ℝ) := X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ
  let P := subleadingPolynomial X
  let C := 1-6*d
  have hOuter :
      (∫ z in (-1 : ℝ)..1,
        (∫ θ in (0 : ℝ)..2*Real.pi, subleadingPolynomial z * subleadingPolynomial (w z θ)) /
          (2*Real.pi)) =
      ∫ z in (-1 : ℝ)..1, -2*P + (P-2*C) * subleadingPolarWeight z + C * (subleadingPolarWeight z)^2 := by
    apply integral_congr
    intro z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hz
    have hAz := subleadingPolar_azimuth hr hz' (subleadingPolynomial z)
    dsimp only at hAz
    change (∫ θ in (0 : ℝ)..2*Real.pi, subleadingPolynomial z * subleadingPolynomial (w z θ)) /
        (2*Real.pi) = _
    rw [hAz]
    change (subleadingPolarWeight z - 2) * (P + C * subleadingPolarWeight z) = _
    ring
  change ((∫ z in (-1 : ℝ)..1,
    (∫ θ in (0 : ℝ)..2*Real.pi, subleadingPolynomial z * subleadingPolynomial (w z θ)) /
      (2*Real.pi)) / 2) = _
  rw [hOuter, subleadingPolar_integral_moments]
  dsimp only [P, C, X, d, subleadingPolynomial]
  ring

/-- The normalized polar integral of one regularized pole against the regular
polynomial. This finite-regulator identity includes both the logarithm and the
polynomial correction. -/
theorem subleadingPolarPolynomial_pole {r ε : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    let X := 1-2*r
    let d := r*(1-r)
    let w (z θ : ℝ) := X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ
    (∫ z in (-1 : ℝ)..1,
      (∫ θ in (0 : ℝ)..2*Real.pi, (((1-z)/2 + ε)⁻¹) * subleadingPolynomial (w z θ)) /
        (2*Real.pi)) / 2 =
      subleadingPolynomial X * Real.log ((1+ε)/ε) +
        (1-6*d) * (1/2 + ε - ε*(1+ε)*Real.log ((1+ε)/ε)) := by
  let X := 1-2*r
  let d := r*(1-r)
  let w (z θ : ℝ) := X*z + Real.sqrt ((1-X^2)*(1-z^2)) * Real.cos θ
  let a (z : ℝ) := (1-z)/2
  let P := subleadingPolynomial X
  let C := 1-6*d
  let f (z : ℝ) := (a z + ε)⁻¹
  let g (z : ℝ) := 1+ε-a z
  have hOrder : (-1 : ℝ) ≤ 1 := by norm_num
  have hDen (z : ℝ) (hz : z ∈ uIcc (-1 : ℝ) 1) : 0 < a z + ε := by
    rw [uIcc_of_le hOrder] at hz
    dsimp only [a]
    linarith [hz.2]
  have hPole : IntervalIntegrable f volume (-1) 1 := by
    have hCont : Continuous (fun z => a z + ε) := by dsimp only [a]; fun_prop
    exact (hCont.continuousOn.inv₀ fun z hz => (hDen z hz).ne').intervalIntegrable
  have hAffine : Continuous g := by dsimp only [g, a]; fun_prop
  have hPoleValue : (∫ z in (-1 : ℝ)..1, f z) = 2*Real.log ((1+ε)/ε) := by
    have hDeriv (z : ℝ) (hz : z ∈ uIcc (-1 : ℝ) 1) :
        HasDerivAt (fun z => -2 * Real.log (a z + ε)) (f z) z := by
      have h : HasDerivAt (fun z => a z + ε) (-(1/2)) z := by
        dsimp only [a]
        simpa only [id_eq, neg_div] using
          (((hasDerivAt_id z).const_sub 1).div_const 2).add_const ε
      have h' := (h.log (hDen z hz).ne').const_mul (-2 : ℝ)
      convert h' using 1
      dsimp only [f]
      ring
    rw [integral_eq_sub_of_hasDerivAt hDeriv hPole,
      Real.log_div (show 1+ε ≠ 0 by positivity) hε.ne']
    norm_num [a]
    ring
  have hAffineValue : (∫ z in (-1 : ℝ)..1, g z) = 1+2*ε := by
    have hDeriv (z : ℝ) : HasDerivAt (fun z => (1/2+ε)*z + z^2/4) (g z) z := by
      have h := hasDerivAt_id z
      convert (h.const_mul (1/2+ε)).add ((h.pow 2).div_const 4) using 1
      · rfl
      · dsimp [id, g, a]
        ring
    rw [integral_eq_sub_of_hasDerivAt (fun z _ => hDeriv z) (hAffine.intervalIntegrable _ _)]
    ring
  have hOuter :
      (∫ z in (-1 : ℝ)..1, (∫ θ in (0 : ℝ)..2*Real.pi, f z * subleadingPolynomial (w z θ)) /
        (2*Real.pi)) =
      ∫ z in (-1 : ℝ)..1, (P-C*ε*(1+ε))*f z + C*g z := by
    apply integral_congr
    intro z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := by simpa only [uIcc_of_le hOrder] using hz
    have hAz := subleadingPolar_azimuth hr hz' (f z)
    dsimp only at hAz
    change (∫ θ in (0 : ℝ)..2*Real.pi, f z * subleadingPolynomial (w z θ)) / (2*Real.pi) = _
    rw [hAz]
    change f z * (P + C * subleadingPolarWeight z) = _
    have hWeight : subleadingPolarWeight z = a z * (1 - a z) := by
      dsimp only [subleadingPolarWeight, a]
      ring
    rw [hWeight]
    dsimp only [f, g]
    have hn := (hDen z hz).ne'
    generalize a z = t at hn ⊢
    field_simp [hn]
    ring
  change ((∫ z in (-1 : ℝ)..1,
    (∫ θ in (0 : ℝ)..2*Real.pi, f z * subleadingPolynomial (w z θ)) / (2*Real.pi)) / 2) =
      P * Real.log ((1+ε)/ε) + C * (1/2 + ε - ε*(1+ε)*Real.log ((1+ε)/ε))
  rw [hOuter, integral_add (hPole.const_mul (P-C*ε*(1+ε))) ((hAffine.intervalIntegrable _ _).const_mul C),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hPoleValue, hAffineValue]
  ring

end QG.Scalar.Scattering
