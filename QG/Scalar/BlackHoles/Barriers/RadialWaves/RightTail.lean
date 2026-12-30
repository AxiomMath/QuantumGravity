import QG.ScalarModel.BlackHoles.Barriers

noncomputable section

namespace QG.Scalar.Barriers

open Complex

def rightLinear (a : ℝ) (n : ℕ) : ℝ := a - n * ((n : ℝ) + 1)

def rightQuadratic (s : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 - s ^ 2

/-- Successive coefficients, beginning with the absent coefficient and the constant. -/
def rightPair (k a s : ℝ) : ℕ → ℂ × ℂ
  | 0 => (0, 1)
  | n + 1 =>
    let p := rightPair k a s n
    (p.2, ((rightLinear a n : ℂ) * p.2 + (↑(2 * k * rightQuadratic s n) : ℂ) * p.1) /
      (2 * I * ((n : ℂ) + 1)))

def rightCoeff (k a s : ℝ) (n : ℕ) : ℂ := (rightPair k a s n).2

/-- Absolute recurrence evaluated at the upper frequency 3/2. -/
def rightMajorantPair (a s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 =>
    let p := rightMajorantPair a s n
    (p.2, (|rightLinear a n| * p.2 + 2 * (3 / 2 : ℝ) * |rightQuadratic s n| * p.1) /
      (2 * ((n : ℝ) + 1)))

def rightMajorant (a s : ℝ) (n : ℕ) : ℝ := (rightMajorantPair a s n).2

theorem right_coeff_recurrence (k a s : ℝ) (n : ℕ) :
    2 * I * ((n : ℂ) + 1) * rightCoeff k a s (n + 1) =
      (rightLinear a n : ℂ) * rightCoeff k a s n +
        (↑(2 * k * rightQuadratic s n) : ℂ) * (rightPair k a s n).1 := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < n + 1).ne'
  have hdiv : 2 * I * ((n : ℂ) + 1) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) Complex.I_ne_zero) hn
  unfold rightCoeff
  rw [rightPair]
  dsimp
  rw [mul_div_cancel₀]
  exact hdiv

private theorem right_pair_norm_le {k : ℝ} (hk : 0 ≤ k) (hkmax : k ≤ 3 / 2) (a s : ℝ)
    (n : ℕ) :
    ‖(rightPair k a s n).1‖ ≤ (rightMajorantPair a s n).1 ∧
    ‖(rightPair k a s n).2‖ ≤ (rightMajorantPair a s n).2 := by
  induction n with
  | zero => simp [rightPair, rightMajorantPair]
  | succ n ih =>
    rw [rightPair, rightMajorantPair]
    let p := rightPair k a s n
    let P := rightMajorantPair a s n
    have h₀ : 0 ≤ P.1 := (norm_nonneg _).trans ih.1
    have hden : ‖(2 : ℂ) * I * ((n : ℂ) + 1)‖ = 2 * ((n : ℝ) + 1) := by
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
        ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine ⟨ih.2, ?_⟩
    dsimp only
    rw [norm_div, hden]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left ih.2 (abs_nonneg _))
      (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkmax (by norm_num))
        (abs_nonneg _)) ih.1 (norm_nonneg _) (by positivity))

theorem right_coeff_norm_le {k : ℝ} (hk : 0 ≤ k) (hkmax : k ≤ 3 / 2)
    (a s : ℝ) (n : ℕ) : ‖rightCoeff k a s n‖ ≤ rightMajorant a s n :=
  (right_pair_norm_le hk hkmax a s n).2

theorem right_majorant_nonneg (a s : ℝ) (n : ℕ) : 0 ≤ rightMajorant a s n :=
  (norm_nonneg _).trans (right_coeff_norm_le (k := 0) (by norm_num) (by norm_num) a s n)

def rightTerm (k a s : ℝ) (x : ℂ) (j : ℕ) : ℂ :=
    2 * I * j * rightCoeff k a s j * x ^ (j + 1) -
      (rightLinear a j : ℂ) * rightCoeff k a s j * x ^ (j + 2) -
      (↑(2 * k * rightQuadratic s (j + 1)) : ℂ) * rightCoeff k a s j * x ^ (j + 3)

theorem right_series_residual (k a s : ℝ) (x : ℂ) (D : ℕ) :
    ∑ j ∈ Finset.range (D + 1), rightTerm k a s x j =
      -(2 * I * (↑(D + 1 : ℕ) : ℂ) * rightCoeff k a s (D + 1) * x ^ (D + 2)) -
      (↑(2 * k * rightQuadratic s (D + 1)) : ℂ) * rightCoeff k a s D * x ^ (D + 3) := by
  induction D with
  | zero =>
    have hr := right_coeff_recurrence k a s 0
    simp only [rightPair, Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero] at hr
    simp only [Finset.sum_range_one, rightTerm, Nat.cast_zero, mul_zero, zero_mul, zero_add,
      Nat.cast_one, mul_one]
    rw [hr]
    ring
  | succ D ih =>
    rw [Finset.sum_range_succ, ih]
    have hr := right_coeff_recurrence k a s (D + 1)
    simp only [rightPair, Nat.cast_add, Nat.cast_one] at hr
    change 2 * I * ((D : ℂ) + 1 + 1) * rightCoeff k a s (D + 1 + 1) =
      (rightLinear a (D + 1) : ℂ) * rightCoeff k a s (D + 1) +
      (↑(2 * k * rightQuadratic s (D + 1)) : ℂ) * rightCoeff k a s D at hr
    simp only [rightTerm, Nat.cast_add, Nat.cast_one]
    rw [show D + 1 + 1 + 1 = D + 3 by omega, show D + 1 + 1 = D + 2 by omega] at *
    rw [hr]
    ring

end QG.Scalar.Barriers
