import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Azimuthal moments and the rational tensor mean. -/

noncomputable section

open Metric intervalIntegral

namespace QG.Scalar.Scattering

theorem subleadingCosIntegral :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ) = 0 := by
  rw [integral_cos, Real.sin_pi, Real.sin_zero, sub_zero]

theorem subleadingCosSqIntegral :
    (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2) = Real.pi / 2 := by
  simp only [integral_cos_sq, Real.sin_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]

theorem subleadingCosIntegral_twoPi :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ) = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

theorem subleadingCosSqIntegral_twoPi :
    (∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ 2) = Real.pi := by
  simp only [integral_cos_sq, Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add]
  ring

private theorem subleadingAzimuth_den_pos {A B : ℝ} (h : |B| < A) (θ : ℝ) :
    0 < A - B * Real.cos θ := by
  have hc : |Real.cos θ| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hb : B * Real.cos θ ≤ |B| := calc
    _ ≤ |B * Real.cos θ| := le_abs_self _
    _ = |B| * |Real.cos θ| := abs_mul _ _
    _ ≤ |B| := mul_le_of_le_one_right (abs_nonneg _) hc
  exact sub_pos.mpr (hb.trans_lt h)

private theorem subleadingAzimuth_rad_pos {A B : ℝ} (h : |B| < A) : 0 < A^2 - B^2 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < A + B by linarith)]

private theorem subleadingAzimuth_reciprocal {A B : ℝ} (h : |B| < A) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, 1 / (A - B * Real.cos θ)) =
      (2 * Real.pi) / Real.sqrt (A^2 - B^2) := by
  let s := Real.sqrt (A^2 - B^2)
  let q := B / (A + s)
  have hs : 0 < s := Real.sqrt_pos.2 (subleadingAzimuth_rad_pos h)
  have hsSq : s^2 = A^2 - B^2 := Real.sq_sqrt (subleadingAzimuth_rad_pos h).le
  have hAs : 0 < A + s := add_pos ((abs_nonneg B).trans_lt h) hs
  have hq : |q| < 1 := by
    rw [show q = B / (A+s) from rfl, abs_div, abs_of_pos hAs, div_lt_one hAs]
    linarith
  have hqLin : (A+s)*q = B := by
    dsimp only [q]
    field_simp [hAs.ne']
  have hqSq : (A+s) * q^2 = A-s := calc
    _ = B*q := by rw [pow_two, ← mul_assoc, hqLin]
    _ = _ := by
      dsimp only [q]
      rw [← mul_div_assoc, div_eq_iff hAs.ne']
      nlinarith [hsSq]
  have hNum : (A+s)*(1-q^2) = 2*s := by linear_combination -hqSq
  have hDen (θ : ℝ) :
      (A+s)*(1+q^2-2*q*Real.cos θ) = 2*(A-B*Real.cos θ) := by
    linear_combination hqSq - 2*Real.cos θ*hqLin
  have hKernel (θ : ℝ) :
      poissonKernel 0 (q : ℂ) (circleMap 0 1 θ) = s * (1 / (A-B*Real.cos θ)) := by
    have hNorm : ‖circleMap 0 1 θ - (q : ℂ)‖^2 = 1+q^2-2*q*Real.cos θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq (circleMap 0 1 θ), norm_circleMap_zero]
      simp only [abs_one, one_pow, Complex.normSq_ofReal, Complex.conj_ofReal,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        circleMap_zero_re, one_mul]
      ring
    rw [poissonKernel_def]
    simp only [sub_zero, norm_circleMap_zero, abs_one, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hNorm]
    rw [← mul_div_mul_left _ _ hAs.ne', hNum, hDen]
    field_simp [(subleadingAzimuth_den_pos h θ).ne']
  have hBall : (q : ℂ) ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs] using hq
  have hDiff : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 1) :=
    (differentiable_const (1 : ℂ)).diffContOnCl
  have hAvg := hDiff.circleAverage_poissonKernel_smul hBall
  have hWeighted : (2 * Real.pi)⁻¹ •
      (∫ θ in (0 : ℝ)..2 * Real.pi, ((s * (1 / (A - B * Real.cos θ)) : ℝ) : ℂ)) = 1 := by
    rw [← hAvg, Real.circleAverage_def]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    change ((s * (1 / (A - B * Real.cos θ)) : ℝ) : ℂ) =
      poissonKernel 0 (q : ℂ) (circleMap 0 1 θ) • (1 : ℂ)
    rw [hKernel, Complex.real_smul, mul_one]
  have hReal := congrArg Complex.re hWeighted
  rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.one_re, integral_const_mul] at hReal
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hπ] at hReal
  apply (eq_div_iff hs.ne').2
  nlinarith [hReal]

private theorem subleadingAzimuth_integral_add {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (f + g) θ) =
      (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) + (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) :=
  integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- The azimuthal mean of the fourth-degree tensor numerator over the affine cosine denominator. -/
theorem subleadingAzimuth {A B : ℝ} (h : |B| < A) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, B^4 * Real.sin θ ^ 4 / (A - B * Real.cos θ)) /
        (2 * Real.pi) =
      (Real.sqrt (A^2-B^2))^3 + (3/2)*A*B^2 - A^3 := by
  let R := A^2-B^2
  let f₀ (θ : ℝ) := R^2 * (1 / (A - B * Real.cos θ))
  let f₁ (_ : ℝ) := 2*A*B^2 - A^3
  let f₂ (θ : ℝ) := (2*B^3 - A^2*B) * Real.cos θ
  let f₃ (θ : ℝ) := (-A*B^2) * Real.cos θ ^ 2
  let f₄ (θ : ℝ) := (-B^3) * Real.cos θ ^ 3
  have hSplit : (∫ θ in (0 : ℝ)..2 * Real.pi, B^4 * Real.sin θ ^ 4 / (A - B * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..2 * Real.pi, f₀ θ + (f₁ θ + (f₂ θ + (f₃ θ + f₄ θ))) := by
    apply intervalIntegral.integral_congr
    intro θ _
    have hSin : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2)^2 := by
      rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2)^2 by ring, Real.sin_sq]
    simp only [hSin, f₀, f₁, f₂, f₃, f₄, R]
    field_simp [(subleadingAzimuth_den_pos h θ).ne']
    ring
  have h₀ : Continuous f₀ := by
    unfold f₀
    exact continuous_const.mul (continuous_const.div (by fun_prop)
      (fun θ => (subleadingAzimuth_den_pos h θ).ne'))
  have h₁ : Continuous f₁ := continuous_const
  have h₂ : Continuous f₂ := by
    unfold f₂
    fun_prop
  have h₃ : Continuous f₃ := by
    unfold f₃
    fun_prop
  have h₄ : Continuous f₄ := by
    unfold f₄
    fun_prop
  rw [hSplit]
  change (∫ θ in (0 : ℝ)..2 * Real.pi, (f₀ + (f₁ + (f₂ + (f₃ + f₄)))) θ) /
    (2 * Real.pi) = _
  rw [subleadingAzimuth_integral_add h₀ (h₁.add (h₂.add (h₃.add h₄))),
    subleadingAzimuth_integral_add h₁ (h₂.add (h₃.add h₄)),
    subleadingAzimuth_integral_add h₂ (h₃.add h₄),
    subleadingAzimuth_integral_add h₃ h₄]
  simp only [f₀, f₁, f₂, f₃, f₄, integral_const_mul, integral_const,
    subleadingAzimuth_reciprocal h, subleadingCosIntegral_twoPi, subleadingCosSqIntegral_twoPi,
    integral_cos_pow_three, Real.sin_two_pi, Real.sin_zero, zero_pow (by decide : (3 : ℕ) ≠ 0)]
  let s := Real.sqrt R
  have hs : 0 < s := Real.sqrt_pos.2 (subleadingAzimuth_rad_pos h)
  have hsSq : s^2 = R := Real.sq_sqrt (subleadingAzimuth_rad_pos h).le
  change _ = s^3 + (3/2)*A*B^2 - A^3
  rw [show Real.sqrt (A^2-B^2) = s from rfl, ← hsSq]
  field_simp [hs.ne', Real.pi_ne_zero]
  ring

end QG.Scalar.Scattering
