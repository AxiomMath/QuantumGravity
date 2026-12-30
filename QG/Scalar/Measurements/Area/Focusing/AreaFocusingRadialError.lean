import QG.Canonical.Faces
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Transfer a uniform stress-density expansion to the weighted affine integral. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

/-- Replacing the radius by the flat affine coordinate costs fourth order
once both the nonlinear radius change and the stress start in degree two. -/
theorem focusing_radius_stress_error {a t R P P₂ M C D E : ℝ}
    (ha : |a| ≤ 1) (hD : 0 ≤ D) (hR : |R| ≤ M) (hR₂ : |R-t| ≤ D*|a|^2)
    (hP₂ : |P₂| ≤ E) (hP : |P-a^2*P₂| ≤ C*|a|^3) :
    |R*P - a^2*(t*P₂)| ≤ (M*C + D*E) * |a|^3 := by
  have hFourth : |a|^4 ≤ |a|^3 := by
    calc
      |a|^4 = |a|^3*|a| := by ring
      _ ≤ |a|^3*1 := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = |a|^3 := by ring
  have hDScale : 0 ≤ D*|a|^2 := (abs_nonneg _).trans hR₂
  have hE : 0 ≤ E := (abs_nonneg _).trans hP₂
  have he : R*P - a^2*(t*P₂) = R*(P-a^2*P₂) + (R-t)*(a^2*P₂) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul R, abs_mul (R-t), abs_mul (a^2), abs_pow]
  calc
    |R| * |P-a^2*P₂| + |R-t| * (|a|^2 * |P₂|) ≤
        M * (C*|a|^3) + (D*|a|^2) * (|a|^2*E) :=
      add_le_add (mul_le_mul hR hP (abs_nonneg _) ((abs_nonneg _).trans hR))
        (mul_le_mul hR₂ (mul_le_mul_of_nonneg_left hP₂ (sq_nonneg _)) (by positivity) hDScale)
    _ = M*C*|a|^3 + (D*|a|^4)*E := by ring
    _ ≤ M*C*|a|^3 + (D*|a|^3)*E :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFourth hD) hE)
    _ = _ := by ring

/-- The full affine segment has kernel mass exactly `b^2/2`. The input
compares `R * P` with its quadratic density `t * P₂` before integrating. -/
theorem focusing_radial_integral_error {G J : ℝ → ℝ} {a b C : ℝ} (hb : 0 ≤ b)
    (hG : IntervalIntegrable (fun t => (b-t) * G t) volume 0 b)
    (hJ : IntervalIntegrable (fun t => (b-t) * J t) volume 0 b)
    (hDensity : ∀ t ∈ Ioc 0 b, |G t - a^2 * J t| ≤ C * |a|^3) :
    |(∫ t in (0 : ℝ)..b, (b-t) * G t) - a^2 * (∫ t in (0 : ℝ)..b, (b-t) * J t)| ≤
      (b^2 / 2) * C * |a|^3 := by
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 b) :
      ‖(b-t) * G t - a^2 * ((b-t) * J t)‖ ≤ (b-t) * (C * |a|^3) := by
    have hWeight : 0 ≤ b-t := sub_nonneg.mpr ht.2
    rw [show (b-t) * G t - a^2 * ((b-t) * J t) =
      (b-t) * (G t - a^2 * J t) by ring,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg hWeight]
    exact mul_le_mul_of_nonneg_left (hDensity t ht) hWeight
  have hWeightCont : Continuous (fun t : ℝ => b-t) := continuous_const.sub continuous_id
  have hBound := intervalIntegral.norm_integral_le_of_norm_le hb (ae_of_all volume hPoint)
    ((hWeightCont.mul continuous_const).intervalIntegrable 0 b)
  have hKernel : (∫ t in (0 : ℝ)..b, b-t) = b^2/2 := by
    have hI : IntervalIntegrable (fun t : ℝ => t) volume 0 b := continuous_id.intervalIntegrable 0 b
    rw [intervalIntegral.integral_sub intervalIntegrable_const hI,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2 ≠ 0)]
    ring
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hG (hJ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hKernel] at hBound
  simpa only [mul_assoc] using hBound

/-- The Volterra identity propagates the uniform quadratic stress size to
the radius, with the same exact affine kernel mass. -/
theorem focusing_quadratic_radius_of_stress_bound {R P : ℝ → ℝ} {a b k M N : ℝ}
    (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hInt : IntervalIntegrable (fun t => (b-t) * (R t * P t)) volume 0 b)
    (hVolterra : R b = b - k * (∫ t in (0 : ℝ)..b, (b-t) * (R t * P t)))
    (hR : ∀ t ∈ Ioc 0 b, |R t| ≤ M) (hP : ∀ t ∈ Ioc 0 b, |P t| ≤ N*|a|^2) :
    |R b-b| ≤ (|k| * (b^2/2) * M * N) * |a|^2 := by
  have hPoint (t : ℝ) (ht : t ∈ Ioc 0 b) : |R t * P t| ≤ M*N*|a|^2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hR t ht) (hP t ht) (abs_nonneg _) hM
  have hZero : IntervalIntegrable (fun t : ℝ => (b-t) * 0) volume 0 b := by simp
  have hIntBound := focusing_radial_integral_error (a := 1) hb hInt hZero
    (C := M*N*|a|^2) (fun t ht => by
      simpa only [mul_zero, sub_zero, abs_one, one_pow, mul_one] using hPoint t ht)
  simp only [mul_zero, intervalIntegral.integral_zero, sub_zero, abs_one, one_pow, mul_one] at hIntBound
  rw [hVolterra, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul]
  exact (mul_le_mul_of_nonneg_left hIntBound (abs_nonneg k)).trans_eq (by ring)

end QG.Scalar.Laboratory
