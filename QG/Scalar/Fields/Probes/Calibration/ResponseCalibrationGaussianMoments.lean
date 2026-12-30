import QG.Scalar.Geometry.CalibrationNative.NativeGaussianKernel
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Complex.Isometry

/-! Exact Gaussian moments in the ordinary coherent coordinates. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Fields

private def gaussianMonomial (m n : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-‖z‖ ^ 2) : ℂ) * conj z ^ m * z ^ n

private theorem complexGaussian_norm_moment (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ k * Real.exp (-‖z‖ ^ 2)) =
      Real.pi * Real.Gamma (((k : ℝ) + 2) / 2) := by
  have hk : (-2 : ℝ) < k := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := k) (by norm_num) hk
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl] at h
  simp only [Real.rpow_natCast, Nat.cast_ofNat,
    show (2 : ℝ) * Real.pi / 2 = Real.pi by ring] at h
  have hpow (r : ℝ) : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
  simpa only [hpow] using h

theorem gaussianMonomial_integrable (m n : ℕ) : Integrable (gaussianMonomial m n) := by
  have hReal : Integrable (fun z : ℂ => ‖z‖ ^ (m+n) * Real.exp (-‖z‖ ^ 2)) := by
    by_contra hn
    have h := complexGaussian_norm_moment (m+n)
    rw [integral_undef hn] at h
    have hp : 0 < Real.pi * Real.Gamma ((((m+n : ℕ) : ℝ) + 2) / 2) :=
      mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by positivity))
    exact hp.ne' h.symm
  refine hReal.mono' (by unfold gaussianMonomial; fun_prop) (.of_forall fun z => ?_)
  rw [gaussianMonomial, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), pow_add]
  exact le_of_eq (by ring)

private theorem gaussianMonomial_diagonal (n : ℕ) :
    (∫ z, gaussianMonomial n n z) = (Real.pi : ℂ) * n.factorial := by
  have he (z : ℂ) : gaussianMonomial n n z =
      ↑(‖z‖ ^ (2*n) * Real.exp (-‖z‖ ^ 2)) := by
    rw [gaussianMonomial, mul_assoc, ← mul_pow, Complex.conj_mul', pow_mul]
    push_cast
    ring
  simp_rw [he]
  rw [integral_complex_ofReal, complexGaussian_norm_moment]
  push_cast
  rw [show ((2 * (n : ℝ) + 2) / 2) = (n : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial, Complex.ofReal_natCast]

private theorem gaussianMonomial_offDiagonal {m n : ℕ} (hmn : m ≠ n) :
    (∫ z, gaussianMonomial m n z) = 0 := by
  let θ : ℝ := Real.pi / ((n : ℝ) - m)
  let u : Circle := Circle.exp θ
  have hdiff : (n : ℝ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn.symm)
  have hu : conj (u : ℂ) ^ m * (u : ℂ) ^ n = -1 := by
    rw [show (u : ℂ) = Complex.exp ((θ : ℂ) * Complex.I) from Circle.coe_exp θ,
      ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hθ : ((θ : ℂ) * ((n : ℂ) - m)) = (Real.pi : ℂ) := by
      simpa only [θ, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_mul] using
        congrArg Complex.ofReal (div_mul_cancel₀ Real.pi hdiff)
    have he : (m : ℂ) * ((θ : ℂ) * -Complex.I) + (n : ℂ) * ((θ : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      linear_combination Complex.I * hθ
    rw [he, Complex.exp_pi_mul_I]
  have hr (z : ℂ) : gaussianMonomial m n (rotation u z) = -gaussianMonomial m n z := by
    rw [gaussianMonomial, (rotation u).norm_map, rotation_apply, map_mul, mul_pow, mul_pow,
      gaussianMonomial]
    calc
      _ = (conj (u : ℂ) ^ m * (u : ℂ) ^ n) *
          (↑(Real.exp (-‖z‖ ^ 2)) * conj z ^ m * z ^ n) := by ring
      _ = _ := by rw [hu, neg_one_mul]
  have h := (rotation u).measurePreserving.integral_comp
    (rotation u).toHomeomorph.measurableEmbedding (gaussianMonomial m n)
  simp_rw [hr, integral_neg] at h
  linear_combination -h / 2

/-- The complex one-mode occupation moment in the original Lebesgue
normalization. Dividing by π gives the standard coherent moment. -/
theorem responseCalibration_gaussianMonomial (m n : ℕ) :
    (∫ z, gaussianMonomial m n z) = if m = n then (Real.pi : ℂ) * n.factorial else 0 := by
  split
  · subst m
    exact gaussianMonomial_diagonal n
  · exact gaussianMonomial_offDiagonal ‹m ≠ n›

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def raiseOccupation (a : ι → ℕ) (i : ι) : ι → ℕ :=
  fun j => a j + if j = i then 1 else 0

private theorem raiseOccupation_sum (a : ι → ℕ) (i : ι) :
    ∑ j, raiseOccupation a i j = (∑ j, a j) + 1 := by
  simp [raiseOccupation, Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem raiseOccupation_injective (i : ι) : Function.Injective
    (fun a : ι → ℕ => raiseOccupation a i) := by
  intro a b h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

private def gaussianProduct (a b : ι → ℕ) (l : ℕ) (z : ι → ℂ) : ℂ :=
  (∑ i, (‖z i‖ ^ 2 : ℝ) : ℂ) ^ l * ∏ i, gaussianMonomial (a i) (b i) (z i)

private def gaussianMass (a : ι → ℕ) : ℂ :=
  ∏ i, (Real.pi : ℂ) * (a i).factorial

private theorem gaussianMass_raise (a : ι → ℕ) (i : ι) :
    gaussianMass (raiseOccupation a i) = ((a i : ℂ) + 1) * gaussianMass a := by
  have h (j : ι) : (Real.pi : ℂ) * (raiseOccupation a i j).factorial =
      (if j = i then ((a i : ℂ) + 1) else 1) * ((Real.pi : ℂ) * (a j).factorial) := by
    by_cases hj : j = i
    · subst j
      simp only [raiseOccupation, ite_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    · simp [raiseOccupation, hj]
  simp only [gaussianMass]
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

private theorem gaussianProduct_succ (a b : ι → ℕ) (l : ℕ) (z : ι → ℂ) :
    gaussianProduct a b (l+1) z =
      ∑ i, gaussianProduct (raiseOccupation a i) (raiseOccupation b i) l z := by
  have hFactor (i j : ι) :
      gaussianMonomial (raiseOccupation a i j) (raiseOccupation b i j) (z j) =
        (if j = i then ((‖z i‖ ^ 2 : ℝ) : ℂ) else 1) * gaussianMonomial (a j) (b j) (z j) := by
    by_cases hj : j = i
    · subst j
      simp only [raiseOccupation, ite_true, gaussianMonomial]
      rw [pow_succ (conj (z i)) (a i), pow_succ (z i) (b i), Complex.ofReal_pow, ← Complex.conj_mul']
      ring
    · simp [raiseOccupation, hj]
  have hProd (i : ι) :
      (∏ j, gaussianMonomial (raiseOccupation a i j) (raiseOccupation b i j) (z j)) =
        (‖z i‖ ^ 2 : ℝ) * ∏ j, gaussianMonomial (a j) (b j) (z j) := by
    simp_rw [hFactor, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  simp only [gaussianProduct, hProd, pow_succ]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The coherent occupation matrix of the radial power. The factor at
selected count $m$ is $(m+\dim)^{\overline l}$ times the base mass.
The formula covers zero selected modes and all off-diagonal entries. -/
theorem responseCalibration_gaussianProduct (a b : ι → ℕ) (l : ℕ) :
    Integrable (gaussianProduct a b l) ∧
      (∫ z, gaussianProduct a b l z) =
        if a = b then gaussianMass a * (((∑ i, a i) + Fintype.card ι).ascFactorial l : ℂ)
        else 0 := by
  induction l generalizing a b with
  | zero =>
    constructor
    · change Integrable (fun z => gaussianProduct a b 0 z)
      simp only [gaussianProduct, pow_zero, one_mul]
      exact Integrable.fintype_prod fun i => gaussianMonomial_integrable (a i) (b i)
    · simp only [gaussianProduct, pow_zero, one_mul, Nat.ascFactorial_zero, Nat.cast_one, mul_one]
      rw [integral_fintype_prod_volume_eq_prod]
      simp_rw [responseCalibration_gaussianMonomial]
      by_cases h : a = b
      · subst b
        simp [gaussianMass]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  | succ l ih =>
    have hh (i : ι) := ih (raiseOccupation a i) (raiseOccupation b i)
    constructor
    · change Integrable (fun z => gaussianProduct a b (l+1) z)
      simp_rw [gaussianProduct_succ]
      exact integrable_finsetSum _ fun i _ => (hh i).1
    · simp_rw [gaussianProduct_succ]
      rw [integral_finsetSum _ (fun i _ => (hh i).1)]
      simp_rw [(hh _).2]
      by_cases h : a = b
      · subst b
        simp only [ite_true, gaussianMass_raise, raiseOccupation_sum]
        have hsum : (∑ i : ι, ((a i : ℂ) + 1)) =
            (((∑ i, a i) + Fintype.card ι : ℕ) : ℂ) := by
          push_cast
          simp [Finset.sum_add_distrib]
        rw [show (∑ i, a i) + 1 + Fintype.card ι = ((∑ i, a i) + Fintype.card ι) + 1 by omega]
        simp_rw [mul_assoc, ← Finset.sum_mul, hsum, Nat.ascFactorial_succ, Nat.cast_mul]
        let d := (∑ i, a i) + Fintype.card ι
        change (d : ℂ) * (gaussianMass a * ((d + 1).ascFactorial l : ℂ)) =
          gaussianMass a * (((d + l : ℕ) : ℂ) * (d.ascFactorial l : ℂ))
        calc
          _ = gaussianMass a * (↑(d * (d + 1).ascFactorial l) : ℂ) := by push_cast; ring
          _ = gaussianMass a * (↑((d + l) * d.ascFactorial l) : ℂ) := by
            rw [Nat.succ_ascFactorial d l]
          _ = _ := by push_cast; ring
      · rw [ite_eq_right h]
        simp_rw [ite_eq_right (fun e => h (raiseOccupation_injective _ e)), Finset.sum_const_zero]

end Product

end QG.Scalar.Fields
