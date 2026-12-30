import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Taylor

/-! Uniform scalar Taylor bounds at a requested order. -/

noncomputable section

open Set
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Derivative bounds on the collar control the Taylor remainder. Outside
the collar the bound uses the uniform bound on values and the distance from the centre. -/
theorem short_polynomial_taylor (m : ℕ) {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ (p : ℝ[X]) {C t : ℝ}, |t| ≤ d →
      (C ≤ d ∨ |t| ≤ d / 2) →
      (∀ s ∈ Icc (-C) C, |p.eval s| ≤ B) →
      (∀ i ≤ m+1, ∀ s ∈ Icc (-d) d, |iteratedDeriv i p.eval s| ≤ B) →
      ∃ u : ℕ → ℝ, u 0 = p.eval t ∧ (∀ i ≤ m, |u i| ≤ K) ∧
        ∀ s ∈ Icc (-C) C,
          |p.eval s - ∑ i ∈ Finset.range (m+1), u i * (s-t)^i| ≤ K * |s-t|^(m+1) := by
  let D : ℝ := max 1 (2 / d)
  let K : ℝ := max 1 (((m:ℝ)+2) * B * D^(m+1))
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hBK : B ≤ K := calc
    _ ≤ ((m:ℝ)+2) * B :=
      le_mul_of_one_le_left hB (by linarith [Nat.cast_nonneg (α := ℝ) m])
    _ ≤ ((m:ℝ)+2) * B * D^(m+1) :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)
    _ ≤ K := le_max_right _ _
  refine ⟨K, le_max_left _ _, ?_⟩
  intro p C t ht hHalf hValue hDeriv
  let u (i : ℕ) := iteratedDeriv i p.eval t / (i.factorial : ℝ)
  have hZero : u 0 = p.eval t := by simp [u]
  have htD : t ∈ Icc (-d) d := abs_le.mp ht
  have hFactorial (i : ℕ) : (1 : ℝ) ≤ i.factorial := by
    exact_mod_cast Nat.factorial_pos i
  have hCoeff (i : ℕ) (hi : i ≤ m) : |u i| ≤ B := by
    dsimp only [u]
    rw [abs_div, abs_of_nonneg (zero_le_one.trans (hFactorial i))]
    exact (div_le_self (abs_nonneg _) (hFactorial i)).trans
      (hDeriv i (hi.trans (Nat.le_succ m)) t htD)
  refine ⟨u, hZero, fun i hi => (hCoeff i hi).trans hBK, ?_⟩
  intro s hs
  by_cases hsD : s ∈ Icc (-d) d
  · by_cases hts : t = s
    · subst s
      have hSum : ∑ i ∈ Finset.range (m+1), u i * (t-t)^i = u 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          rw [sub_self, zero_pow hi, mul_zero]
        · simp
      rw [hSum, hZero, sub_self, abs_zero]
      positivity
    have hp : ContDiff ℝ ∞ p.eval := by simpa using p.contDiff_aeval (𝕜 := ℝ) ∞
    have hp' : ContDiff ℝ (m+1 : ℕ) p.eval := hp.of_le (by simp)
    obtain ⟨z, hz, hRem⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (n := m) hts (by exact_mod_cast hp'.contDiffOn)
    have hzD : z ∈ Icc (-d) d := uIcc_subset_Icc htD hsD (uIoo_subset_uIcc_self hz)
    have hWithin (i : ℕ) :
        iteratedDerivWithin i p.eval (uIcc t s) t = iteratedDeriv i p.eval t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hts)
        (hp.contDiffAt.of_le (by simp)) left_mem_uIcc
    have hPoly : taylorWithinEval p.eval m (uIcc t s) t s =
        ∑ i ∈ Finset.range (m+1), u i * (s-t)^i := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hWithin, smul_eq_mul]
      dsimp only [u]
      rw [div_eq_mul_inv]
      ring
    rw [← hPoly, hRem, abs_div, abs_mul, abs_pow,
      abs_of_nonneg (zero_le_one.trans (hFactorial (m+1)))]
    exact (div_le_self (by positivity) (hFactorial (m+1))).trans
      (mul_le_mul_of_nonneg_right ((hDeriv (m+1) le_rfl z hzD).trans hBK) (by positivity))
  · have hCd : ¬ C ≤ d := fun h => hsD ⟨(neg_le_neg h).trans hs.1, hs.2.trans h⟩
    have htSmall := hHalf.resolve_left hCd
    have hsLarge : d < |s| := lt_of_not_ge fun h => hsD (abs_le.mp h)
    have hTriangle := abs_add_le (s-t) t
    rw [sub_add_cancel] at hTriangle
    have hGap : d / 2 ≤ |s-t| := by linarith only [hsLarge, htSmall, hTriangle]
    have hScale : 1 ≤ D * |s-t| := calc
      _ = (2 / d) * (d / 2) := by field_simp
      _ ≤ D * |s-t| := mul_le_mul (le_max_right _ _) hGap (by positivity) hD₀
    let R := (D * |s-t|)^(m+1)
    have hR : 1 ≤ R := one_le_pow₀ hScale
    have hTerm (i : ℕ) (hi : i ≤ m) : |u i * (s-t)^i| ≤ B * R := by
      rw [abs_mul, abs_pow]
      have hPower : |s-t|^i ≤ R :=
        (pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_left (abs_nonneg _) hD) i).trans
          (pow_le_pow_right₀ hScale (hi.trans (Nat.le_succ m)))
      exact mul_le_mul (hCoeff i hi) hPower (by positivity) hB
    calc
      _ ≤ |p.eval s| + |∑ i ∈ Finset.range (m+1), u i * (s-t)^i| := abs_sub _ _
      _ ≤ B * R + ∑ i ∈ Finset.range (m+1), B * R := by
        apply add_le_add ((hValue s hs).trans (le_mul_of_one_le_right hB hR))
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i hi => hTerm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = (((m:ℝ)+2) * B * D^(m+1)) * |s-t|^(m+1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        dsimp only [R]
        rw [mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QG.Scalar.Fields
