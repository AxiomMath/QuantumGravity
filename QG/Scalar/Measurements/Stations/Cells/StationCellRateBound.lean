import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds for the finite angular sum after conformal differentiation. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Bounded angular coefficients give a uniform rate estimate in the grid
size and angular parameter. -/
theorem stationCellRateBound (j l : ℕ) {w C : ℝ} (hw : 0 < w) (hC : 0 ≤ C) :
    ∃ K > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ {m : ℝ}, 0 ≤ m → ∀ (u : Fin (j + 1) → ℝ),
      (∀ k, |u k| ≤ C) → ∀ v : ℝ, (w / N) ^ l * v =
        ∑ k : Fin (j + 1), (m * (m + 1) * (w / N) ^ 2) ^ k.val / (w / N) ^ j * u k →
      |v| ≤ K * (N : ℝ) ^ (j + l) * (1 + m / N) ^ (2 * j) := by
  let K := (j + 1 : ℝ) * (C + 1) * (1 + w ^ 2) ^ j / w ^ (j + l)
  refine ⟨K, by positivity, ?_⟩
  intro N hN m hm u hu v hv
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNOne : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let t := w / (N : ℝ)
  let B := 1 + m / (N : ℝ)
  let A := m * (m + 1) * t ^ 2
  let D := (1 + w ^ 2) * B ^ 2
  have ht : 0 < t := div_pos hw hNPos
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hm hNPos.le)
  have hBPos : 0 ≤ B := zero_le_one.trans hB
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (sq_nonneg w)) (one_le_pow₀ hB)
  have hFirst : m / (N : ℝ) ≤ B := by dsimp [B]; linarith
  have hSecond : (m + 1) / (N : ℝ) ≤ B := by
    dsimp [B]
    rw [add_div]
    have hInv : (1 : ℝ) / N ≤ 1 := (div_le_iff₀ hNPos).2 (by simpa using hNOne)
    linarith
  have hAD : A ≤ D := by
    calc
      A = (m / (N : ℝ)) * ((m + 1) / (N : ℝ)) * w ^ 2 := by
        dsimp [A, t]
        ring
      _ ≤ B * B * w ^ 2 := mul_le_mul_of_nonneg_right
        (mul_le_mul hFirst hSecond (div_nonneg (by linarith) hNPos.le) hBPos) (sq_nonneg w)
      _ = w ^ 2 * B ^ 2 := by ring
      _ ≤ D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg B)
  change t ^ l * v = ∑ k : Fin (j + 1), A ^ k.val / t ^ j * u k at hv
  have hCleared : t ^ (j + l) * v = ∑ k : Fin (j + 1), A ^ k.val * u k := by
    rw [pow_add, mul_assoc, hv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [ht.ne']
  have hSum : |∑ k : Fin (j + 1), A ^ k.val * u k| ≤ (j + 1 : ℝ) * (C + 1) * D ^ j := by
    calc
      _ ≤ ∑ k : Fin (j + 1), |A ^ k.val * u k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (j + 1), D ^ j * (C + 1) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg (pow_nonneg hA _)]
        exact mul_le_mul
          ((pow_le_pow_left₀ hA hAD _).trans (pow_le_pow_right₀ hD (Nat.le_of_lt_succ k.isLt)))
          ((hu k).trans (by linarith)) (abs_nonneg _) (pow_nonneg (zero_le_one.trans hD) _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring
  have hAbs : t ^ (j + l) * |v| ≤ (j + 1 : ℝ) * (C + 1) * D ^ j := by
    rw [← abs_of_nonneg (pow_nonneg ht.le (j + l)), ← abs_mul, hCleared]
    exact hSum
  calc
    |v| ≤ ((j + 1 : ℝ) * (C + 1) * D ^ j) / t ^ (j + l) :=
      (le_div_iff₀ (pow_pos ht _)).2 (by simpa only [mul_comm |v|] using hAbs)
    _ = _ := by
      change _ = K * (N : ℝ) ^ (j + l) * B ^ (2 * j)
      dsimp [K, t, D]
      rw [mul_pow, ← pow_mul, div_pow]
      field_simp [hw.ne', hNPos.ne']


end QG.Scalar.Measurements.Stations
