import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Polynomial coefficient operations for the angular parameter in the station recurrence. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The coefficient of degree `k` after multiplying by the affine factor
`u + a * v` in the angular parameter `a`. -/
def stationCellProduct (u v : ℝ) (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  u * g k + v * (if k = 0 then 0 else g (k - 1))

/-- Evaluation of a product is unchanged by a larger cutoff once the
coefficient sequence vanishes above its prescribed degree. -/
theorem stationCellProduct_eval (u v a : ℝ) (g : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hg : ∀ k, i < k → g k = 0) :
    (∑ k ∈ Finset.range (j + 2), a ^ k * stationCellProduct u v g k) =
      (u + a * v) * (∑ k ∈ Finset.range (i + 1), a ^ k * g k) := by
  have hTruncate (n : ℕ) (hn : i + 1 ≤ n) :
      (∑ k ∈ Finset.range n, a ^ k * g k) = ∑ k ∈ Finset.range (i + 1), a ^ k * g k := by
    symm
    apply Finset.sum_subset (Finset.range_mono hn)
    intro k _ hk
    have hk' : i < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [hg k hk', mul_zero]
  have hShift :
      (∑ k ∈ Finset.range (j + 2), a ^ k * (if k = 0 then 0 else g (k - 1))) =
        a * (∑ k ∈ Finset.range (j + 1), a ^ k * g k) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ, mul_left_comm, mul_comm]
  calc
    _ = u * (∑ k ∈ Finset.range (j + 2), a ^ k * g k) +
        v * (∑ k ∈ Finset.range (j + 2), a ^ k * (if k = 0 then 0 else g (k - 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      unfold stationCellProduct
      ring
    _ = _ := by
      rw [hShift, hTruncate (j + 2) (by omega), hTruncate (j + 1) (by omega)]
      ring

/-- An affine factor raises the coefficient cutoff by at most one. -/
theorem stationCellProduct_zero (u v : ℝ) (g : ℕ → ℝ) {i k : ℕ} (hk : i + 1 < k)
    (hg : ∀ l, i < l → g l = 0) : stationCellProduct u v g k = 0 := by
  simp [stationCellProduct, hg k (by omega), hg (k - 1) (by omega)]

/-- Differentiation commutes with evaluation of the coefficient sum at the
tested point, including one extra coefficient that is identically zero. -/
theorem stationCellDerivative_eval (a : ℝ) (f : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ)
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) (hzero : f (j + 1) = 0) :
    (∑ k ∈ Finset.range (j + 2), a ^ k * deriv (f k) x) =
      deriv (fun z => ∑ k ∈ Finset.range (j + 1), a ^ k * f k z) x := by
  rw [Finset.sum_range_succ, hzero, deriv_zero, Pi.zero_apply, mul_zero, add_zero,
    deriv_fun_sum (fun k _ => (hf k).const_mul (a ^ k))]
  simp only [deriv_const_mul_field]


end QG.Scalar.Measurements.Stations
