import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! Geometric summability of the later-row price with a polynomial weight. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The later-row price has one inverse power of the scale left after weighting,
which is summable for factor-eight growth. -/
theorem newton_row_rate (q : ℕ → ℝ) (hq : ∀ i, 0 < q i)
    (hStep : ∀ i, q (i + 1) = 8 * q i) (k : ℕ)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hG : ∀ᶠ i : ℕ in atTop, g (i + 1) ≤ 6 * (q i ^ (k + 1))⁻¹) :
    Summable (fun i => g i * (1 + 32 * q i) ^ k) := by
  have hScale (i : ℕ) : q i = q 0 * (8 : ℝ) ^ i := by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i hi =>
      rw [hStep i, hi, pow_succ]
      ring
  have hLower (i : ℕ) : q 0 ≤ q i := by
    rw [hScale i]
    exact le_mul_of_one_le_right (hq 0).le (one_le_pow₀ (by norm_num))
  let C : ℝ := (q 0)⁻¹ + 256
  have hWeight (i : ℕ) : 1 + 32 * q (i + 1) ≤ C * q i := by
    have hOne : 1 ≤ (q 0)⁻¹ * q i := by
      rw [← inv_mul_cancel₀ (hq 0).ne']
      exact mul_le_mul_of_nonneg_left (hLower i) (inv_nonneg.mpr (hq 0).le)
    calc
      1 + 32 * q (i + 1) = 1 + 256 * q i := by rw [hStep i]; ring
      _ ≤ (q 0)⁻¹ * q i + 256 * q i := add_le_add hOne le_rfl
      _ = C * q i := (add_mul _ _ _).symm
  have hInv : Summable (fun i => (q i)⁻¹) := by
    refine ((summable_geometric_of_lt_one (r := (8 : ℝ)⁻¹)
      (by norm_num) (by norm_num)).mul_right (q 0)⁻¹).congr ?_
    intro i
    rw [hScale i, mul_inv_rev, inv_pow]
  apply (summable_nat_add_iff 1).mp
  apply (hInv.mul_left (6 * C ^ k)).of_norm_bounded_eventually_nat
  filter_upwards [hG] with i hi
  have hBase : 0 ≤ 1 + 32 * q (i + 1) := by
    have := hq (i + 1)
    positivity
  rw [Real.norm_of_nonneg (mul_nonneg (hg _) (pow_nonneg hBase _))]
  calc
    g (i + 1) * (1 + 32 * q (i + 1)) ^ k
        ≤ (6 * (q i ^ (k + 1))⁻¹) * (1 + 32 * q (i + 1)) ^ k :=
      mul_le_mul_of_nonneg_right hi (pow_nonneg hBase _)
    _ ≤ (6 * (q i ^ (k + 1))⁻¹) * (C * q i) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBase (hWeight i) _)
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg (hq i).le _)))
    _ = (6 * C ^ k) * (q i)⁻¹ := by
      rw [mul_pow, pow_succ, mul_inv_rev]
      calc
        _ = (6 * C ^ k) * (q i)⁻¹ * ((q i ^ k)⁻¹ * q i ^ k) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ (hq i).ne'), mul_one]

end QG.Scalar.Fields
