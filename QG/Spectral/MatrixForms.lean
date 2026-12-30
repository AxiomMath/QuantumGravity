import QG.Recognition.JointDomains

/-! The finite double commutator and its truncated-weight estimate. -/

noncomputable section
open scoped BigOperators ComplexConjugate

namespace QG.Spectral

variable {ι : Type}

/-- The form obtained by restricting the rows and columns to the same finite set. -/
def finiteMatrixForm (s : Finset ι) (T : ι → ι → ℂ) (u v : ι → ℂ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ s, conj (u m) * T m n * v n

/-- The real form difference for multiplication by a real weight. -/
def finiteWeightedFormDifference (s : Finset ι) (T : ι → ι → ℂ) (u : ι → ℂ)
    (w : ι → ℝ) : ℝ :=
  (finiteMatrixForm s T (fun i => (w i : ℂ) * u i) (fun i => (w i : ℂ) * u i)).re -
    (finiteMatrixForm s T (fun i => (↑(w i ^ 2) : ℂ) * u i) u).re

private theorem matrixRealEntry_symm {T : ι → ι → ℂ} (hT : ∀ m n, conj (T m n) = T n m)
    (u : ι → ℂ) (m n : ι) :
    (conj (u m) * T m n * u n).re = (conj (u n) * T n m * u m).re := by
  have he : conj (conj (u m) * T m n * u n) = conj (u n) * T n m * u m := by
    rw [map_mul, map_mul, Complex.conj_conj, hT]
    ring
  rw [← he, Complex.conj_re]

/-- Real-part form of the finite double commutator identity. -/
theorem finiteDoubleCommutator (s : Finset ι) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m) (u : ι → ℂ) (w : ι → ℝ) :
    finiteWeightedFormDifference s T u w =
      -(1 / 2 : ℝ) * ∑ m ∈ s, ∑ n ∈ s, (w m - w n) ^ 2 * (conj (u m) * T m n * u n).re := by
  let z (m n : ι) := (conj (u m) * T m n * u n).re
  let F (m n : ι) := (w m * w n - w m ^ 2) * z m n
  have hexpand : finiteWeightedFormDifference s T u w = ∑ m ∈ s, ∑ n ∈ s, F m n := by
    simp only [finiteWeightedFormDifference, finiteMatrixForm, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    have hreal (r : ℝ) (a : ℂ) : ((r : ℂ) * a).re = r * a.re := by
      simp [Complex.mul_re]
    rw [show conj ((w m : ℂ) * u m) * T m n * ((w n : ℂ) * u n) =
        (↑(w m * w n) : ℂ) * (conj (u m) * T m n * u n) by
          rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring,
      show conj ((↑(w m ^ 2) : ℂ) * u m) * T m n * u n =
        (↑(w m ^ 2) : ℂ) * (conj (u m) * T m n * u n) by
          rw [map_mul, Complex.conj_ofReal]
          ring, hreal, hreal]
    simp only [F, z]
    ring
  have hswap : ∑ m ∈ s, ∑ n ∈ s, F m n = ∑ m ∈ s, ∑ n ∈ s, F n m := Finset.sum_comm
  calc
    finiteWeightedFormDifference s T u w = ∑ m ∈ s, ∑ n ∈ s, F m n := hexpand
    _ = (1 / 2 : ℝ) * ∑ m ∈ s, ∑ n ∈ s, (F m n + F n m) := by
      simp_rw [Finset.sum_add_distrib, ← hswap]
      ring
    _ = -(1 / 2 : ℝ) * ∑ m ∈ s, ∑ n ∈ s, (w m - w n) ^ 2 * z m n := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      simp only [F]
      rw [show z n m = z m n from matrixRealEntry_symm hT u n m]
      ring

/-- The absolute form difference is bounded by the squared row differences,
weighted by the squared input coefficients and counted by columns. -/
theorem finiteDoubleCommutatorBound (s : Finset ι) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m) (u : ι → ℂ) (w : ι → ℝ) :
    |finiteWeightedFormDifference s T u w| ≤
      (1 / 2 : ℝ) * ∑ n ∈ s, ‖u n‖ ^ 2 * ∑ m ∈ s, ‖T m n‖ * (w m - w n) ^ 2 := by
  let z (m n : ι) := (w m - w n) ^ 2 * (conj (u m) * T m n * u n).re
  let K (m n : ι) := ‖T m n‖ * (w m - w n) ^ 2
  have hK (m n : ι) : K m n = K n m := by
    dsimp [K]
    rw [← hT m n, Complex.norm_conj, show (w m - w n) ^ 2 = (w n - w m) ^ 2 by ring]
  have hentry (m n : ι) : |z m n| ≤ ((‖u m‖ ^ 2 + ‖u n‖ ^ 2) / 2) * K m n := by
    have hinner := Complex.abs_re_le_norm (conj (u m) * T m n * u n)
    simp only [norm_mul, Complex.norm_conj] at hinner
    calc
      |z m n| = (w m - w n) ^ 2 * |(conj (u m) * T m n * u n).re| := by
        simp only [z, abs_mul, abs_of_nonneg (sq_nonneg (w m - w n))]
      _ ≤ (w m - w n) ^ 2 * (‖u m‖ * ‖T m n‖ * ‖u n‖) :=
        mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
      _ = (‖u m‖ * ‖u n‖) * K m n := by dsimp [K]; ring
      _ ≤ ((‖u m‖ ^ 2 + ‖u n‖ ^ 2) / 2) * K m n :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖u m‖ - ‖u n‖)])
          (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hswap : ∑ m ∈ s, ∑ n ∈ s, ‖u m‖ ^ 2 * K m n =
      ∑ m ∈ s, ∑ n ∈ s, ‖u n‖ ^ 2 * K m n := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    rw [hK m n]
  have hsum : ∑ m ∈ s, ∑ n ∈ s, ((‖u m‖ ^ 2 + ‖u n‖ ^ 2) / 2) * K m n =
      ∑ n ∈ s, ‖u n‖ ^ 2 * ∑ m ∈ s, K m n := by
    calc
      _ = (1 / 2 : ℝ) * ((∑ m ∈ s, ∑ n ∈ s, ‖u m‖ ^ 2 * K m n) +
          (∑ m ∈ s, ∑ n ∈ s, ‖u n‖ ^ 2 * K m n)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ = ∑ m ∈ s, ∑ n ∈ s, ‖u n‖ ^ 2 * K m n := by rw [hswap]; ring
      _ = ∑ n ∈ s, ‖u n‖ ^ 2 * ∑ m ∈ s, K m n := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
  rw [finiteDoubleCommutator s T hT, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  change |∑ m ∈ s, ∑ n ∈ s, z m n| ≤ ∑ n ∈ s, ‖u n‖ ^ 2 * ∑ m ∈ s, K m n
  rw [← hsum]
  calc
    _ ≤ ∑ m ∈ s, |∑ n ∈ s, z m n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ s, ∑ n ∈ s, |z m n| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => hentry m n

private theorem abs_min_sub_min_le (a b R : ℝ) : |min a R - min b R| ≤ |a - b| := by
  simpa using abs_min_sub_min_le_max a R b R

theorem truncation_relative (a b R : ℝ) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    |min a R - min b R| ≤ min b R * |a / b - 1| := by
  by_cases h : b ≤ R
  · rw [min_eq_left h, div_sub_one hb.ne', abs_div, abs_of_pos hb, mul_div_cancel₀ _ hb.ne']
    simpa only [min_eq_left h] using abs_min_sub_min_le a b R
  · have hRb : R ≤ b := le_of_not_ge h
    rw [min_eq_right hRb]
    by_cases haR : a ≤ R
    · have hab : a ≤ b := haR.trans hRb
      rw [min_eq_left haR, abs_of_nonpos (sub_nonpos.mpr haR),
        abs_of_nonpos (sub_nonpos.mpr ((div_le_one₀ hb).mpr hab))]
      have hmul : R * (a / b) ≤ a := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hb).mpr
        calc
          R * a ≤ b * a := mul_le_mul_of_nonneg_right hRb ha.le
          _ = a * b := mul_comm _ _
      linarith
    · rw [min_eq_right (le_of_not_ge haR), sub_self, abs_zero]
      positivity

/-- The truncated form estimate with an explicit bound on the exceptional columns. -/
theorem finiteTruncatedDoubleCommutator (s E : Finset ι) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m) (u : ι → ℂ) (b d : ι → ℝ)
    (hb : ∀ n, 0 < b n) (hd : ∀ n, 0 < d n) {R c C : ℝ}
    (hR : 0 < R) (hc : 0 < c) (hC : 0 ≤ C)
    (hregular : ∀ n ∈ s, n ∉ E →
      ∑ m ∈ s, ‖T m n‖ / d n * (b m / b n - 1) ^ 2 ≤ c / 2)
    (hexceptional : ∀ n ∈ s, n ∈ E →
      ∑ m ∈ s, ‖T m n‖ * (b m - b n) ^ 2 ≤ 2 * C) :
    |finiteWeightedFormDifference s T u (fun n => min (b n) R)| ≤
      (c / 4) * (∑ n ∈ s, d n * (min (b n) R) ^ 2 * ‖u n‖ ^ 2) +
        C * ∑ n ∈ s, ‖u n‖ ^ 2 := by
  classical
  let w (n : ι) := min (b n) R
  have hcol (n : ι) (hn : n ∈ s) :
      ∑ m ∈ s, ‖T m n‖ * (w m - w n) ^ 2 ≤
        (c / 2) * d n * (w n) ^ 2 + 2 * C := by
    by_cases he : n ∈ E
    · calc
        _ ≤ ∑ m ∈ s, ‖T m n‖ * (b m - b n) ^ 2 := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
            (abs_min_sub_min_le (b m) (b n) R) 2
        _ ≤ 2 * C := hexceptional n hn he
        _ ≤ _ := le_add_of_nonneg_left
          (mul_nonneg (mul_nonneg (div_nonneg hc.le (by norm_num)) (hd n).le) (sq_nonneg _))
    · calc
        _ ≤ (d n * (w n) ^ 2) * ∑ m ∈ s, ‖T m n‖ / d n * (b m / b n - 1) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro m _
          have hsq : (w m - w n) ^ 2 ≤ (w n) ^ 2 * (b m / b n - 1) ^ 2 := by
            simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
              (truncation_relative (b m) (b n) R (hb m) (hb n) hR) 2
          calc
            _ ≤ ‖T m n‖ * ((w n) ^ 2 * (b m / b n - 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
            _ = _ := by field_simp [(hd n).ne']
        _ ≤ (d n * (w n) ^ 2) * (c / 2) :=
          mul_le_mul_of_nonneg_left (hregular n hn he) (mul_nonneg (hd n).le (sq_nonneg _))
        _ ≤ _ := by
          rw [show d n * (w n) ^ 2 * (c / 2) = c / 2 * d n * (w n) ^ 2 by ring]
          exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ n ∈ s, ‖u n‖ ^ 2 * ∑ m ∈ s, ‖T m n‖ * (w m - w n) ^ 2 :=
      finiteDoubleCommutatorBound s T hT u w
    _ ≤ (1 / 2 : ℝ) * ∑ n ∈ s, ‖u n‖ ^ 2 * ((c / 2) * d n * (w n) ^ 2 + 2 * C) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
        mul_le_mul_of_nonneg_left (hcol n hn) (sq_nonneg _)) (by norm_num)
    _ = _ := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      change (1 / 2 : ℝ) * (‖u n‖ ^ 2 * ((c / 2) * d n * (w n) ^ 2 + 2 * C)) =
        c / 4 * (d n * (w n) ^ 2 * ‖u n‖ ^ 2) + C * ‖u n‖ ^ 2
      ring

/-- The estimate for the powers of the positive number weight. -/
theorem finitePowerDoubleCommutator (s E : Finset ι) (T : ι → ι → ℂ)
    (hT : ∀ m n, conj (T m n) = T n m) (u : ι → ℂ) (d : ι → ℝ)
    (hd : ∀ n, 0 < d n) (p : ℝ) {R c C : ℝ} (hR : 0 < R) (hc : 0 < c) (hC : 0 ≤ C)
    (hregular : ∀ n ∈ s, n ∉ E →
      ∑ m ∈ s, ‖T m n‖ / d n * ((d m / d n) ^ (p - 1 / 2) - 1) ^ 2 ≤ c / 2)
    (hexceptional : ∀ n ∈ s, n ∈ E →
      ∑ m ∈ s, ‖T m n‖ * (d m ^ (p - 1 / 2) - d n ^ (p - 1 / 2)) ^ 2 ≤ 2 * C) :
    |finiteWeightedFormDifference s T u (fun n => min (d n ^ (p - 1 / 2)) R)| ≤
      (c / 4) * (∑ n ∈ s, d n * (min (d n ^ (p - 1 / 2)) R) ^ 2 * ‖u n‖ ^ 2) +
        C * ∑ n ∈ s, ‖u n‖ ^ 2 := by
  refine finiteTruncatedDoubleCommutator s E T hT u (fun n => d n ^ (p - 1 / 2)) d
    (fun n => Real.rpow_pos_of_pos (hd n) _) hd hR hc hC ?_ hexceptional
  intro n hn he
  simpa only [Real.div_rpow (hd _).le (hd n).le] using hregular n hn he

end QG.Spectral
