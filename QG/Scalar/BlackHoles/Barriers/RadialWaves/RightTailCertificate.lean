import QG.Scalar.BlackHoles.Barriers.RadialWaves.RightTailIntegral

noncomputable section

namespace QG.Scalar.Barriers

private def rightGap (a b : ℕ) : ℕ := (a - b) + (b - a)

private theorem rightGap_cast (a b : ℕ) : (rightGap a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total b a with h | h
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast h
    simp only [rightGap, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr h')]
  · have h' : (a : ℝ) ≤ b := by exact_mod_cast h
    simp only [rightGap, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr h')]
    ring

private theorem rightGap_linear (a n : ℕ) :
    (rightGap a (n * (n + 1)) : ℝ) = |rightLinear a n| := by
  rw [rightGap_cast, rightLinear]
  push_cast
  rfl

private theorem rightGap_quadratic (s n : ℕ) :
    (rightGap (n ^ 2) (s ^ 2) : ℝ) = |rightQuadratic s n| := by
  rw [rightGap_cast, rightQuadratic]
  push_cast
  rfl

private def rightScaledWeight (n : ℕ) : ℕ := 2 ^ n * n.factorial

private theorem rightScaledWeight_pos (n : ℕ) : 0 < rightScaledWeight n :=
  Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos n)

private theorem rightScaledWeight_succ (n : ℕ) :
    (rightScaledWeight (n + 1) : ℝ) = 2 * ((n : ℝ) + 1) * rightScaledWeight n := by
  simp only [rightScaledWeight, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Pair of successive numerators for the absolute recurrence, scaled by `2^j j!`. -/
private def rightScaledPair (a s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let p := rightScaledPair a s n
    (p.2, rightGap a (n * (n + 1)) * p.2 + 6 * n * rightGap (n ^ 2) (s ^ 2) * p.1)

private theorem right_scaled_pair (a s : ℕ) (n : ℕ) :
    ((rightScaledPair a s n).1 : ℝ) * (2 * n) =
      (rightScaledWeight n : ℝ) * (rightMajorantPair a s n).1 ∧
    ((rightScaledPair a s n).2 : ℝ) = (rightScaledWeight n : ℝ) * rightMajorant a s n := by
  induction n with
  | zero => norm_num [rightScaledPair, rightScaledWeight, rightMajorantPair, rightMajorant]
  | succ n ih =>
    constructor
    · change ((rightScaledPair a s n).2 : ℝ) * (2 * (↑(n + 1 : ℕ) : ℝ)) =
          (rightScaledWeight (n + 1) : ℝ) * rightMajorant a s n
      rw [rightScaledWeight_succ, ih.2]
      push_cast
      ring
    · unfold rightMajorant
      rw [rightScaledPair, rightMajorantPair]
      dsimp only
      push_cast
      rw [rightGap_linear, rightGap_quadratic, rightScaledWeight_succ, ih.2]
      have he : (6 : ℝ) * n * |rightQuadratic s n| * (rightScaledPair a s n).1 =
          3 * |rightQuadratic s n| * rightScaledWeight n * (rightMajorantPair a s n).1 := by
        calc
          _ = 3 * |rightQuadratic s n| * ((rightScaledPair a s n).1 * (2 * (n : ℝ))) := by ring
          _ = _ := by rw [ih.1]; ring
      rw [he]
      have hn : (n : ℝ) + 1 ≠ 0 := (by positivity : (0 : ℝ) < n + 1).ne'
      unfold rightMajorant
      field_simp

private theorem right_majorant_scaled_ratio (a s n : ℕ) :
    rightMajorant a s n = ((rightScaledPair a s n).2 : ℝ) / rightScaledWeight n := by
  have h : (rightScaledWeight n : ℝ) ≠ 0 := by exact_mod_cast (rightScaledWeight_pos n).ne'
  apply (eq_div_iff h).2
  rw [(right_scaled_pair a s n).2, mul_comm]

private def rightCertificateDenominator : ℕ := 57 * rightScaledWeight 56 * 28 ^ 57

private def rightCertificateNumerator (a s : ℕ) : ℕ :=
  2 * 57 * 28 * (rightScaledPair a s 56).2 +
    3 * rightGap (56 ^ 2) (s ^ 2) * 112 * (rightScaledPair a s 55).2

private theorem right_certificate_fraction (m n q w p : ℝ) (hw : 0 < w) (hp : 0 < p) :
    2 * (m / (112 * w)) / p + 2 * (3 / 2 : ℝ) * q * (n / w) / (57 * (p * 28)) =
      (2 * 57 * 28 * m + 3 * q * 112 * n) / (57 * (112 * w) * (p * 28)) := by
  field_simp

set_option maxRecDepth 2048 in
private theorem right_certificate_ratio (a s : ℕ) :
    rightResidualJ a s 28 55 =
      (rightCertificateNumerator a s : ℝ) / rightCertificateDenominator := by
  let m : ℝ := (rightScaledPair a s 56).2
  let n : ℝ := (rightScaledPair a s 55).2
  let q : ℝ := rightGap (56 ^ 2) (s ^ 2)
  let w : ℝ := rightScaledWeight 55
  let p : ℝ := (28 : ℝ) ^ (56 : ℕ)
  have hw : (rightScaledWeight 56 : ℝ) = 112 * w := by
    have H := rightScaledWeight_succ 55
    change (rightScaledWeight 56 : ℝ) = 2 * ((55 : ℝ) + 1) * w at H
    simpa only [show 2 * ((55 : ℝ) + 1) = 112 by norm_num] using H
  have hz : (28 : ℝ) ^ (57 : ℕ) = p * 28 := pow_succ _ _
  have hM : rightMajorant a s 56 = m / (112 * w) := by
    have H := right_majorant_scaled_ratio a s 56
    change rightMajorant a s 56 = m / (rightScaledWeight 56 : ℝ) at H
    rw [hw] at H
    exact H
  have hN : rightMajorant a s 55 = n / w := right_majorant_scaled_ratio a s 55
  have hq : |rightQuadratic (s : ℝ) 56| = q := (rightGap_quadratic s 56).symm
  have hoff : (0 : ℝ) < w := by
    change (0 : ℝ) < (rightScaledWeight 55 : ℝ)
    exact_mod_cast rightScaledWeight_pos 55
  have hp : (0 : ℝ) < p := by dsimp [p]; positivity
  have hL : rightResidualJ a s 28 55 =
      2 * (m / (112 * w)) / p + 2 * (3 / 2 : ℝ) * q * (n / w) / (57 * (p * 28)) := by
    change 2 * rightMajorant a s 56 / p +
      2 * (3 / 2 : ℝ) * |rightQuadratic (s : ℝ) 56| * rightMajorant a s 55 /
        (((55 : ℝ) + 2) * (28 : ℝ) ^ (57 : ℕ)) = _
    rw [hM, hN, hq, hz, show (55 : ℝ) + 2 = 57 by norm_num]
  have hnum : (rightCertificateNumerator a s : ℝ) = 2 * 57 * 28 * m + 3 * q * 112 * n := by
    have hcast (u v z : ℕ) : (↑(2 * 57 * 28 * u + 3 * v * 112 * z : ℕ) : ℝ) =
        2 * 57 * 28 * u + 3 * v * 112 * z := by push_cast; ring
    exact hcast (rightScaledPair a s 56).2 (rightGap (56 ^ 2) (s ^ 2)) (rightScaledPair a s 55).2
  have hden : (rightCertificateDenominator : ℝ) = 57 * (112 * w) * (p * 28) := by
    have hcast (u v : ℕ) : (↑(57 * u * v : ℕ) : ℝ) = 57 * u * v := by push_cast; rfl
    calc
      _ = 57 * (rightScaledWeight 56 : ℝ) * (↑((28 : ℕ) ^ 57) : ℝ) :=
        hcast (rightScaledWeight 56) (28 ^ 57)
      _ = _ := by rw [hw, Nat.cast_pow, Nat.cast_ofNat, hz]
  rw [hnum, hden]
  exact hL.trans (right_certificate_fraction m n q w p hoff hp)

private theorem right_certificate_integer_check {l s : ℕ}
    (hs : (s = 0 ∧ l ≤ 6) ∨ (s = 2 ∧ 2 ≤ l ∧ l ≤ 6)) :
    rightCertificateNumerator (l * (l + 1)) s * 10 ^ 18 < 4 * rightCertificateDenominator := by
  rcases hs with ⟨rfl, hl⟩ | ⟨rfl, hlo, hhi⟩ <;> interval_cases l <;> decide

/-- Exact integer certificate for the twelve retained scalar and axial rows. -/
theorem rightResidualJ_28_55_lt {l s : ℕ}
    (hs : (s = 0 ∧ l ≤ 6) ∨ (s = 2 ∧ 2 ≤ l ∧ l ≤ 6)) :
    rightResidualJ ((l : ℝ) * (l + 1)) s 28 55 < 4 / (10 : ℝ) ^ (18 : ℕ) := by
  rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, right_certificate_ratio]
  have hd : 0 < (rightCertificateDenominator : ℝ) := by
    have hn : 0 < rightCertificateDenominator := by
      unfold rightCertificateDenominator
      exact Nat.mul_pos (Nat.mul_pos (by decide) (rightScaledWeight_pos _)) (by decide)
    exact_mod_cast hn
  have h := right_certificate_integer_check hs
  apply (div_lt_div_iff₀ hd (by positivity)).2
  exact_mod_cast h

end QG.Scalar.Barriers
