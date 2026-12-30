import QG.Scalar.Measurements.Area.Exterior.AreaExteriorLegendreDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The same corrected ray at zero momentum and in the positive low band. -/

noncomputable section
open MeasureTheory QG.ScalarModel.BH Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private legendre_smooth from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite
open private exteriorAngularIntegral_bound
  from QG.Scalar.Measurements.Area.Exterior.AreaExteriorAngularDecay

/-- All positive angular degrees have zero zonal mean on the original
interval. The derivative of the Legendre flux integrates to zero at
the two degenerate endpoints. -/
theorem areaExteriorZonal_integral_zero {l : ℕ} (hl : 0 < l) :
    (∫ u in (-1 : ℝ)..1, areaExteriorZonal l u) = 0 := by
  let P := legendre l
  let M : ℝ := (l : ℝ)*((l : ℝ)+1)
  have hp := legendre_smooth l
  have hM : M ≠ 0 := (mul_pos (by exact_mod_cast hl) (by positivity)).ne'
  have hP' : ContDiff ℝ 1 (deriv P) := ContDiff.deriv' (n := 1) (hp.of_le (by simp))
  have hDiff (u : ℝ) : HasDerivAt (fun u => (1-u^2) * deriv P u) (-M*P u) u := by
    have hd : HasDerivAt (fun u : ℝ => 1-u^2) (-2*u) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow 2) using 1
      ring
    convert hd.fun_mul ((hP'.differentiable one_ne_zero u).hasDerivAt) using 1
    have h := areaLegendre_iteratedEquation l 0 u
    simp only [iteratedDeriv_zero, Nat.cast_zero,
      sub_zero, zero_add, mul_one, iteratedDeriv_succ, P, M] at h ⊢
    linear_combination -h
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hDiff u) (hp.continuous.const_mul (-M) |>.intervalIntegrable (-1) 1)
  norm_num only [one_pow, sub_self, zero_mul, sub_zero, neg_sq, intervalIntegral.integral_const_mul] at hInt
  have hZero : (∫ u in (-1 : ℝ)..1, P u) = 0 :=
    (mul_eq_zero.mp hInt).resolve_left (neg_ne_zero.mpr hM)
  change (∫ u in (-1 : ℝ)..1, (P u : ℂ)) = 0
  rw [intervalIntegral.integral_of_le (by norm_num), integral_complex_ofReal,
    ← intervalIntegral.integral_of_le (by norm_num), hZero, Complex.ofReal_zero]

private theorem areaExteriorZonal_norm (l : ℕ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    ‖areaExteriorZonal l u‖ ≤ 1 := by
  simpa only [areaExteriorZonal, Complex.norm_real, Real.norm_eq_abs, iteratedDeriv_zero,
    Nat.mul_zero, pow_zero] using areaLegendre_iteratedDeriv_bound l 0 hu

private theorem areaExteriorZonal_angular_norm (l : ℕ) (q : ℝ) :
    ‖exteriorAngularIntegral (Complex.I * (q : ℂ)) (areaExteriorZonal l)‖ ≤ 2 := by
  refine (exteriorAngularIntegral_bound (areaExteriorZonal l) q).trans ?_
  have hP : Continuous (areaExteriorZonal l) := Complex.continuous_ofReal.comp (legendre_smooth l).continuous
  calc
    _ ≤ ∫ _ in (-1 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by norm_num) (hP.norm.intervalIntegrable _ _)
        intervalIntegrable_const (fun _ hu => areaExteriorZonal_norm l hu)
    _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]

private theorem areaExteriorZonal_angular_norm_nonzero {l : ℕ} (hl : 0 < l) (q : ℝ) :
    ‖exteriorAngularIntegral (Complex.I * (q : ℂ)) (areaExteriorZonal l)‖ ≤ 4*|q| := by
  let P := areaExteriorZonal l
  let E (u : ℝ) := Complex.exp (Complex.I * (q : ℂ) * (1 + (u : ℂ)))
  have hP : Continuous P := Complex.continuous_ofReal.comp (legendre_smooth l).continuous
  have hE : Continuous E := by unfold E; fun_prop
  have hEq : exteriorAngularIntegral (Complex.I * (q : ℂ)) P =
      ∫ u in (-1 : ℝ)..1, (E u - 1) * P u := by
    simp_rw [sub_mul, one_mul]
    rw [intervalIntegral.integral_sub (f := fun u => E u * P u)
      ((hE.mul hP).intervalIntegrable _ _) (hP.intervalIntegrable _ _)]
    rw [show (∫ u in (-1 : ℝ)..1, P u) = 0 from areaExteriorZonal_integral_zero hl, sub_zero]
    rfl
  rw [hEq]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
  calc
    _ ≤ ∫ _ in (-1 : ℝ)..1, 2*|q| := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hE.sub continuous_const).mul hP).norm.intervalIntegrable _ _)
        intervalIntegrable_const (fun u hu => ?_)
      have h : Complex.I * (q : ℂ) * (1 + (u : ℂ)) = Complex.I * (↑(q*(1+u)) : ℂ) := by
        push_cast
        ring
      change ‖(Complex.exp (Complex.I * (q : ℂ) * (1 + (u : ℂ))) - 1) * P u‖ ≤ _
      rw [h, norm_mul]
      refine (mul_le_mul_of_nonneg_left (areaExteriorZonal_norm l hu) (norm_nonneg _)).trans ?_
      rw [mul_one]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hu.1] : 0 ≤ 1+u), mul_comm |q|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu.2]) (abs_nonneg _)
    _ = _ := by norm_num [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Low-frequency pointwise prices for every angular degree, at the
same weighted radial ray. All positive degrees gain one power at
zero, which gives integrability for the tensor tail with measure dq/q. -/
theorem exteriorAngularRay_legendre_low {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (p : ℝ) (l : ℕ) :
    ‖exteriorAngularRay f (areaExteriorZonal l) p‖ ≤ 2 * ∫ r, |r * deriv f r| ∧
    (0 < l → ‖exteriorAngularRay f (areaExteriorZonal l) p‖ ≤
      4*|p| * ∫ r, |r^2 * deriv f r|) := by
  let G (r : ℝ) := ((r * deriv f r : ℝ) : ℂ) *
    exteriorAngularIntegral (Complex.I * (p : ℂ) * (r : ℂ)) (areaExteriorZonal l)
  have hG (r : ℝ) : ‖G r‖ = |r * deriv f r| *
      ‖exteriorAngularIntegral (Complex.I * (↑(p*r) : ℂ)) (areaExteriorZonal l)‖ := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_mul, mul_assoc]
  have h₁c : HasCompactSupport (fun r : ℝ => r * deriv f r) := hc.deriv.mul_left
  have h₂c : HasCompactSupport (fun r : ℝ => r^2 * deriv f r) := hc.deriv.mul_left
  have h₁ : Integrable (fun r => |r * deriv f r|) :=
    (continuous_id.mul (hf.continuous_deriv (by simp))).abs.integrable_of_hasCompactSupport
      (h₁c.comp_left abs_zero)
  have h₂ : Integrable (fun r => |r^2 * deriv f r|) :=
    ((continuous_id.pow 2).mul (hf.continuous_deriv (by simp))).abs.integrable_of_hasCompactSupport
      (h₂c.comp_left abs_zero)
  change ‖∫ r in Ioi (0 : ℝ), G r‖ ≤ _ ∧ (0 < l → ‖∫ r in Ioi (0 : ℝ), G r‖ ≤ _)
  constructor
  · refine (norm_integral_le_of_norm_le (h₁.const_mul 2).integrableOn (ae_of_all _ fun r => ?_)).trans ?_
    · rw [hG, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (areaExteriorZonal_angular_norm l (p*r)) (abs_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral h₁ (ae_of_all _ fun _ => abs_nonneg _)) (by norm_num)
  · intro hl
    refine (norm_integral_le_of_norm_le
      (h₂.const_mul (4*|p|)).integrableOn (ae_of_all _ fun r => ?_)).trans ?_
    · rw [hG]
      calc
        _ ≤ |r * deriv f r| * (4*|p*r|) :=
          mul_le_mul_of_nonneg_left (areaExteriorZonal_angular_norm_nonzero hl (p*r)) (abs_nonneg _)
        _ = _ := by simp only [abs_mul, abs_pow]; ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral h₂ (ae_of_all _ fun _ => abs_nonneg _)) (by positivity)

end QG.Scalar.Laboratory
