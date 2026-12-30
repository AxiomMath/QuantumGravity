import QG.ScalarModel.LabEnclosures
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The Gaussian coefficient Gram and its radius moment on the full
Lebesgue space of complex readings. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory.CoherentIntegrals

open ScalarModel.Lab

private theorem radial_integral (m : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ m * Real.exp (-‖z‖ ^ 2)) =
      Real.pi * Real.Gamma (((m : ℝ) + 2) / 2) := by
  simpa only [Real.rpow_natCast, Real.rpow_two, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    using Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := m) (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg m))

private def monomial (k a b : ℕ) (z : ℂ) : ℂ :=
  (↑(‖z‖ ^ (2 * k) * Real.exp (-‖z‖ ^ 2)) : ℂ) * z ^ a * (conj z) ^ b

private theorem monomial_integrable (k a b : ℕ) : Integrable (monomial k a b) := by
  have hCont : Continuous (monomial k a b) := by unfold monomial; fun_prop
  refine (integrable_norm_iff hCont.aestronglyMeasurable).1 ?_
  have hNorm (z : ℂ) : ‖monomial k a b z‖ = ‖z‖ ^ (2 * k + a + b) * Real.exp (-‖z‖ ^ 2) := by
    simp only [monomial, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), Real.abs_exp, pow_add]
    ring
  simp_rw [hNorm]
  by_contra h
  have hIntegral := radial_integral (2 * k + a + b)
  rw [integral_undef h] at hIntegral
  exact (ne_of_gt (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity)))) hIntegral.symm

private theorem angular_integral_zero (m : ℤ) (hm : m ≠ 0) :
    (∫ θ in Ioo (-Real.pi) Real.pi, Complex.exp (((m : ℂ) * Complex.I) * θ)) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero)]
  have hExp : Complex.exp (((m : ℂ) * Complex.I) * Real.pi) =
      Complex.exp (((m : ℂ) * Complex.I) * (↑(-Real.pi : ℝ) : ℂ)) := calc
    _ = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I) +
        ((m : ℂ) * Complex.I) * (↑(-Real.pi : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hExp, sub_self, zero_div]

private theorem monomial_integral_off_diagonal (k a b : ℕ) (hab : a ≠ b) :
    (∫ z : ℂ, monomial k a b z) = 0 := by
  let m : ℤ := (a : ℤ) - b
  have hm : m ≠ 0 := by dsimp [m]; omega
  let ang := fun θ : ℝ => Complex.exp (((m : ℂ) * Complex.I) * θ)
  let rad := fun r : ℝ => (r : ℂ) * (↑(|r| ^ (2 * k) * Real.exp (-|r| ^ 2)) : ℂ) *
    (r : ℂ) ^ a * (r : ℂ) ^ b
  have hPolar : (∫ z : ℂ, monomial k a b z) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, rad p.1 * ang p.2 := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
    have hPhase :
        Complex.exp ((p.2 : ℂ) * Complex.I) ^ a *
          (conj (Complex.exp ((p.2 : ℂ) * Complex.I))) ^ b = ang p.2 := by
      rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, m, Int.cast_sub, Int.cast_natCast]
      ring
    rw [monomial, Complex.norm_polarCoord_symm, Complex.polarCoord_symm_apply, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I,
      map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
    change (p.1 : ℂ) * _ = _
    rw [← hPhase]
    unfold rad
    ring
  rw [hPolar, Measure.volume_eq_prod, setIntegral_prod_mul, angular_integral_zero m hm, mul_zero]

private theorem monomial_integral_diagonal (k a : ℕ) :
    (∫ z : ℂ, monomial k a a z) = (Real.pi : ℂ) * ((a + k).factorial : ℂ) := by
  have hMono (z : ℂ) :
      monomial k a a z = (↑(‖z‖ ^ (2 * (a + k)) * Real.exp (-‖z‖ ^ 2)) : ℂ) := by
    unfold monomial
    rw [mul_assoc, ← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow ‖z‖ 2,
      ← Complex.ofReal_pow (‖z‖ ^ 2) a, ← Complex.ofReal_mul]
    congr 1
    rw [← pow_mul, show 2 * (a + k) = 2 * k + 2 * a by omega, pow_add]
    ring
  simp_rw [hMono, integral_complex_ofReal, radial_integral]
  rw [show (((2 * (a + k) : ℕ) : ℝ) + 2) / 2 = ((a + k : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Complex.ofReal_mul, Complex.ofReal_natCast]

private def atom (a : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-‖z‖ ^ 2 / 2) : ℂ) * (z ^ a / (Real.sqrt a.factorial : ℝ))

private theorem coefficient_prod {d : ℕ} (a : Fin d → ℕ) (z : Readings d) :
    coefficient a z = ∏ i, atom (a i) (z i) := by
  unfold coefficient atom
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum]
  congr 2
  simp only [radiusSq, ← Finset.sum_neg_distrib, ← Finset.sum_div]

private def moment (k a b : ℕ) (z : ℂ) : ℂ :=
  monomial k a b z / ((Real.sqrt a.factorial : ℝ) * (Real.sqrt b.factorial : ℝ) : ℝ)

private theorem moment_eq (k a b : ℕ) (z : ℂ) :
    moment k a b z = (‖z‖ ^ (2 * k) : ℝ) * (atom a z * conj (atom b z)) := by
  have hExp : Real.exp (-‖z‖ ^ 2) = Real.exp (-‖z‖ ^ 2 / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [moment, monomial, atom, hExp, Complex.ofReal_mul, map_mul, map_div₀, map_pow, Complex.conj_ofReal]
  rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv, div_eq_mul_inv]
  ring

private theorem moment_integrable (k a b : ℕ) : Integrable (moment k a b) :=
  (monomial_integrable k a b).div_const _

private theorem moment_integral_of_ne (k a b : ℕ) (h : a ≠ b) :
    (∫ z : ℂ, moment k a b z) = 0 := by
  unfold moment
  rw [integral_div, monomial_integral_off_diagonal k a b h, zero_div]

private theorem moment_integral_self (k a : ℕ) :
    (∫ z : ℂ, moment k a a z) = (Real.pi : ℂ) * ((a + k).factorial : ℂ) / a.factorial := by
  unfold moment
  rw [integral_div, monomial_integral_diagonal, Real.mul_self_sqrt (by positivity),
    Complex.ofReal_natCast]

private theorem coefficient_moment_prod {d : ℕ} (k a b : Fin d → ℕ) (z : Readings d) :
    (∏ i, moment (k i) (a i) (b i) (z i)) =
      (∏ i, (‖z i‖ ^ (2 * k i) : ℝ) : ℂ) * (coefficient a z * conj (coefficient b z)) := by
  simp only [coefficient_prod, moment_eq, map_prod, Finset.prod_mul_distrib]

private theorem coefficient_moment_integrable {d : ℕ} (k a b : Fin d → ℕ) :
    Integrable (fun z : Readings d =>
      (∏ i, (‖z i‖ ^ (2 * k i) : ℝ) : ℂ) * (coefficient a z * conj (coefficient b z))) := by
  simp_rw [← coefficient_moment_prod, volume_pi]
  exact Integrable.fintype_prod_dep (fun i => moment_integrable (k i) (a i) (b i))

private theorem coefficient_moment_integral {d : ℕ} (k a b : Fin d → ℕ) :
    (∫ z : Readings d, (∏ i, (‖z i‖ ^ (2 * k i) : ℝ) : ℂ) *
      (coefficient a z * conj (coefficient b z))) =
      if a = b then (Real.pi : ℂ) ^ d * ∏ i, ((a i + k i).factorial : ℂ) / (a i).factorial else 0 := by
  simp_rw [← coefficient_moment_prod, integral_fintype_prod_volume_eq_prod]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    simp_rw [moment_integral_self, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (moment_integral_of_ne _ _ _ hi)

theorem coefficient_inner_integrable {d : ℕ} (a b : Fin d → ℕ) :
    Integrable (fun z : Readings d => coefficient a z * conj (coefficient b z)) := by
  simpa using coefficient_moment_integrable (fun _ => 0) a b

theorem coefficient_gram {d : ℕ} (a b : Fin d → ℕ) :
    (∫ z : Readings d, coefficient a z * conj (coefficient b z)) =
      if a = b then (Real.pi : ℂ) ^ d else 0 := by
  have hFactorial (i : Fin d) : ((a i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simpa [hFactorial] using coefficient_moment_integral (fun _ => 0) a b

private theorem coefficient_coordinate_integrable {d : ℕ} (a b : Fin d → ℕ) (i : Fin d) :
    Integrable (fun z : Readings d => (‖z i‖ ^ 2 : ℝ) * (coefficient a z * conj (coefficient b z))) := by
  let k := fun j : Fin d => if j = i then 1 else 0
  have hProduct (z : Readings d) : (∏ j, (↑(‖z j‖ ^ (2 * k j)) : ℂ)) = ↑(‖z i‖ ^ 2) := by
    simp [k, mul_ite, pow_ite, apply_ite Complex.ofReal]
  simpa only [hProduct] using coefficient_moment_integrable k a b

private theorem coefficient_coordinate_integral {d : ℕ} (a b : Fin d → ℕ) (i : Fin d) :
    (∫ z : Readings d, (‖z i‖ ^ 2 : ℝ) * (coefficient a z * conj (coefficient b z))) =
      if a = b then (Real.pi : ℂ) ^ d * ((a i : ℂ) + 1) else 0 := by
  let k := fun j : Fin d => if j = i then 1 else 0
  have hProduct (z : Readings d) : (∏ j, (↑(‖z j‖ ^ (2 * k j)) : ℂ)) = ↑(‖z i‖ ^ 2) := by
    simp [k, mul_ite, pow_ite, apply_ite Complex.ofReal]
  have hFactor (j : Fin d) :
      ((a j + k j).factorial : ℂ) / (a j).factorial = if j = i then (a i : ℂ) + 1 else 1 := by
    have hFactorial : ((a j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    by_cases hji : j = i
    · subst j
      simp [k, Nat.factorial_succ, hFactorial]
    · simp [k, hji, hFactorial]
  simpa only [hProduct, hFactor, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    using coefficient_moment_integral k a b

theorem coefficient_radius_integrable {d : ℕ} (a b : Fin d → ℕ) :
    Integrable (fun z : Readings d => (radiusSq z : ℂ) * (coefficient a z * conj (coefficient b z))) := by
  simp only [radiusSq, Complex.ofReal_sum, Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => coefficient_coordinate_integrable a b i

theorem coefficient_radius_gram {d : ℕ} (a b : Fin d → ℕ) :
    (∫ z : Readings d, (radiusSq z : ℂ) * (coefficient a z * conj (coefficient b z))) =
      if a = b then (Real.pi : ℂ) ^ d * (d + ∑ i, (a i : ℂ)) else 0 := by
  simp only [radiusSq, Complex.ofReal_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => coefficient_coordinate_integrable a b i)]
  simp_rw [coefficient_coordinate_integral]
  split
  · simp only [*, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin, mul_one]
    ring
  · simp [*]

end QG.Scalar.Measurements.Laboratory.CoherentIntegrals
