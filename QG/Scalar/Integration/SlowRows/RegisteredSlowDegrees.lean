import QG.ScalarModel.BlackHoles.ClockScale
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Nat.Choose.Bounds

/-! Degrees and smooth dyadic weights for the slow occupation correction. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel.BH (r)

set_option autoImplicit false

/-- The occupation correction degree at scale `r k` and dyadic cell `i`. -/
def slowDegree (k i : ℕ) : ℕ :=
  min k (3 * (2*k-i)) / 512

theorem slowDegree_le (k i : ℕ) : slowDegree k i ≤ k / 512 :=
  Nat.div_le_div_right (min_le_left _ _)

theorem slowDegree_pow_le (k i : ℕ) :
    (2 : ℝ) ^ slowDegree k i ≤ (r k) ^ (1/512 : ℝ) := by
  have hMul : slowDegree k i * 512 ≤ k :=
    (Nat.mul_le_mul_right 512 (slowDegree_le k i)).trans (Nat.div_mul_le_self _ _)
  have hReal : (slowDegree k i : ℝ) * 512 ≤ (k : ℝ) := by exact_mod_cast hMul
  calc
    (2 : ℝ) ^ slowDegree k i = (2 : ℝ) ^ (slowDegree k i : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((k : ℝ) * (1/512 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (r k) ^ (1/512 : ℝ) := by
      rw [r, ← Real.rpow_natCast, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- The signed finite binomial correction. The natural binomial coefficient
is already zero beyond the degree. -/
def slowBinomial (m n : ℕ) : ℝ :=
  (-1 : ℝ)^n * (m.choose n : ℝ) / (n+1 : ℝ)

theorem slowBinomial_zero (m : ℕ) : slowBinomial m 0 = 1 := by simp [slowBinomial]

theorem slowBinomial_eq_zero_of_lt {m n : ℕ} (h : m < n) : slowBinomial m n = 0 := by
  simp [slowBinomial, Nat.choose_eq_zero_of_lt h]

theorem slowBinomial_abs_le (m n : ℕ) : |slowBinomial m n| ≤ (2 : ℝ)^m := by
  rw [slowBinomial, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity : 0 ≤ (n+1 : ℝ))]
  exact (div_le_self (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans
    (by exact_mod_cast Nat.choose_le_two_pow m n)

theorem slowBinomial_cell_abs_le (k i n : ℕ) :
    |slowBinomial (slowDegree k i) n| ≤ (r k) ^ (1/512 : ℝ) :=
  (slowBinomial_abs_le _ _).trans (slowDegree_pow_le _ _)

/-- Smooth decreasing cutoff used at each dyadic scale. -/
def slowDyadicCutoff (x : ℝ) : ℝ := 1 - Real.smoothTransition (x - 1)

theorem slowDyadicCutoff_antitone : Antitone slowDyadicCutoff := by
  intro x y hxy
  exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hxy 1)) 1

theorem slowDyadicCutoff_one {x : ℝ} (hx : x ≤ 1) : slowDyadicCutoff x = 1 := by
  rw [slowDyadicCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx), sub_zero]

theorem slowDyadicCutoff_zero {x : ℝ} (hx : 2 ≤ x) : slowDyadicCutoff x = 0 := by
  rw [slowDyadicCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private def slowCutoff (i : ℕ) (x : ℝ) : ℝ :=
  slowDyadicCutoff ((1+x)/(2 : ℝ)^i)

private def slowCumulative (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | i+1 => if i < 2*k then slowCutoff i else fun _ => 1

/-- The dyadic partition includes the whole tail in its last cell. -/
def slowXi (k i : ℕ) (x : ℝ) : ℝ :=
  slowCumulative k (i+1) x - slowCumulative k i x

private theorem slowCutoff_smooth (i : ℕ) : ContDiff ℝ ∞ (slowCutoff i) := by
  unfold slowCutoff slowDyadicCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem slowCumulative_smooth (k i : ℕ) : ContDiff ℝ ∞ (slowCumulative k i) := by
  cases i with
  | zero => exact contDiff_const
  | succ j =>
    simp only [slowCumulative]
    split
    · exact slowCutoff_smooth j
    · exact contDiff_const

theorem slowXi_smooth (k i : ℕ) : ContDiff ℝ ∞ (slowXi k i) :=
  (slowCumulative_smooth k (i+1)).sub (slowCumulative_smooth k i)

private theorem slowCutoff_one {i : ℕ} {x : ℝ} (h : 1+x ≤ (2 : ℝ)^i) :
    slowCutoff i x = 1 := by
  exact slowDyadicCutoff_one ((div_le_iff₀ (by positivity : 0 < (2 : ℝ)^i)).2
    (by simpa only [one_mul] using h))

private theorem slowCutoff_zero {i : ℕ} {x : ℝ} (h : (2 : ℝ)^(i+1) ≤ 1+x) :
    slowCutoff i x = 0 := by
  have hArg : 2 ≤ (1+x)/(2 : ℝ)^i :=
    (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^i)).2
      (by simpa only [pow_succ, mul_comm] using h)
  exact slowDyadicCutoff_zero hArg

private theorem slowCutoff_le_succ (i : ℕ) (x : ℝ) :
    slowCutoff i x ≤ slowCutoff (i+1) x := by
  by_cases hx : 0 ≤ 1+x
  · unfold slowCutoff
    exact slowDyadicCutoff_antitone (div_le_div_of_nonneg_left hx (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ i)))
  · have hOne (j : ℕ) : slowCutoff j x = 1 :=
      slowCutoff_one ((le_of_not_ge hx).trans (by positivity))
    rw [hOne, hOne]

theorem slowXi_nonneg (k i : ℕ) (x : ℝ) : 0 ≤ slowXi k i x := by
  apply sub_nonneg.mpr
  cases i with
  | zero =>
    simp only [slowCumulative]
    split
    · exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
    · exact zero_le_one
  | succ j =>
    simp only [slowCumulative]
    by_cases hj : j+1 < 2*k
    · rw [ite_eq_left hj, ite_eq_left (by omega : j < 2*k)]
      exact slowCutoff_le_succ j x
    · rw [ite_eq_right hj]
      split
      · exact sub_le_self _ (Real.smoothTransition.nonneg _)
      · rfl

private theorem slowXi_sum_prefix (k m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range m, slowXi k i x = slowCumulative k m x := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, slowXi]
    ring

theorem slowXi_sum (k : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (2*k+1), slowXi k i x = 1 := by
  rw [slowXi_sum_prefix, slowCumulative, ite_eq_right (Nat.lt_irrefl _)]

theorem slowXi_support_lower {k i : ℕ} {x : ℝ} (hi : 0 < i) (h : slowXi k i x ≠ 0) :
    (2 : ℝ)^(i-1) < 1+x := by
  cases i with
  | zero => omega
  | succ j =>
    change (2 : ℝ)^j < 1+x
    by_contra! hx
    have hNext : 1+x ≤ (2 : ℝ)^(j+1) :=
      hx.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
    apply h
    by_cases hPrevCell : j < 2*k <;> by_cases hNextCell : j+1 < 2*k <;>
      simp [slowXi, slowCumulative, hPrevCell, hNextCell, slowCutoff_one hx,
        slowCutoff_one hNext]

theorem slowXi_support_upper {k i : ℕ} {x : ℝ} (hi : i < 2*k) (h : slowXi k i x ≠ 0) :
    1+x < (2 : ℝ)^(i+1) := by
  by_contra! hx
  have hHere := slowCutoff_zero hx
  apply h
  cases i with
  | zero => simp only [slowXi, slowCumulative, ite_eq_left hi, hHere, sub_self]
  | succ j =>
    have hPrev : (2 : ℝ)^(j+1) ≤ 1+x :=
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (j+1))).trans hx
    simp only [slowXi, slowCumulative, ite_eq_left hi, ite_eq_left (by omega : j < 2*k),
      hHere, slowCutoff_zero hPrev, sub_self]

/-- Each active cell is restricted to its dyadic neighborhood on the
admitted annular counts, including the merged final cell and scale zero. -/
theorem slowXi_support_admitted {k i M : ℕ} (hi : i ≤ 2*k)
    (hM : (M : ℝ) ≤ r k ^ 2 * Real.exp (-2 * Real.sqrt (Real.log (r k))))
    (h : slowXi k i M ≠ 0) :
    1 + (M : ℝ) ∈ Set.Icc (r i / 2) (2 * r i) := by
  have hPow (j : ℕ) : (2 : ℝ) ^ (j+1) = 2 * r j := by
    rw [r, pow_succ, mul_comm]
  constructor
  · cases i with
    | zero =>
      norm_num [r]
      linarith [Nat.cast_nonneg (α := ℝ) M]
    | succ j =>
      have hl : r j < 1 + (M : ℝ) := by
        simpa [r] using slowXi_support_lower (Nat.succ_pos j) h
      change (2 : ℝ) ^ (j+1) / 2 ≤ 1 + (M : ℝ)
      rw [hPow j, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
  · rw [← hPow i]
    by_cases hInterior : i < 2*k
    · exact (slowXi_support_upper hInterior h).le
    · have heq : i = 2*k := by omega
      subst i
      have hExp : Real.exp (-2 * Real.sqrt (Real.log (r k))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.sqrt_nonneg (Real.log (r k))])
      have hCount : (M : ℝ) ≤ r k ^ 2 :=
        hM.trans (mul_le_of_le_one_right (sq_nonneg _) hExp)
      have hDyadic : r k ^ 2 = (2 : ℝ) ^ (2*k) := by
        rw [r, ← pow_mul, Nat.mul_comm k 2]
      have hScale : 1 ≤ (2 : ℝ) ^ (2*k) := one_le_pow₀ (by norm_num)
      rw [hDyadic] at hCount
      rw [pow_succ]
      linarith

end QG.Scalar.Integration.RegisteredSplitting
