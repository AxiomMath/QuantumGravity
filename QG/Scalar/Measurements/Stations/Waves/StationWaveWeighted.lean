import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

/-! Finite weighted sums of the wave currents and energies. -/

open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Collect all orders through `j` with two powers of `D` per lost order. -/
def stationWaveWeight (D : ℝ) (j : ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), D^(2*(j-i)) * E i

theorem stationWaveWeight_step (D : ℝ) (j : ℕ) (E : ℕ → ℝ) :
    stationWaveWeight D (j+1) E = E (j+1) + D^2 * stationWaveWeight D j E := by
  unfold stationWaveWeight
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, mul_zero, pow_zero, one_mul, Finset.mul_sum]
  rw [add_comm (E (j+1))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show 2*(j+1-i) = 2+2*(j-i) by omega, pow_add, mul_assoc]

theorem stationWaveWeight_last {D : ℝ} (hD : 1 ≤ D) (j : ℕ) (E : ℕ → ℝ)
    (hE : ∀ i ≤ j, 0 ≤ E i) : E j ≤ stationWaveWeight D j E := by
  have h := Finset.single_le_sum (f := fun i => D^(2*(j-i)) * E i)
    (fun i hi => mul_nonneg (pow_nonneg (zero_le_one.trans hD) _)
      (hE i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    (Finset.mem_range.mpr (Nat.lt_succ_self j))
  simpa [stationWaveWeight] using h

theorem stationWaveWeight_div {D B : ℝ} (hD : 1 ≤ D) (hB : 0 ≤ B) (j : ℕ)
    (E R : ℕ → ℝ) (hE : ∀ i ≤ j, 0 ≤ E i)
    (hR : ∀ i ≤ j, |R i| ≤ B * (E i + D^2 * ∑ a ∈ Finset.range i, E a)) :
    |stationWaveWeight D j R| ≤ B * ((j:ℝ)+1) * stationWaveWeight D j E := by
  let w (i : ℕ) := D^(2*(j-i))
  have hw (i : ℕ) : 0 ≤ w i := pow_nonneg (zero_le_one.trans hD) _
  have hPrefix (i : ℕ) (hi : i ≤ j) :
      w i * (E i + D^2 * ∑ a ∈ Finset.range i, E a) ≤ stationWaveWeight D j E := by
    have hCoeff (a : ℕ) (ha : a < i) : w i * D^2 ≤ w a := by
      dsimp only [w]
      rw [← pow_add]
      exact pow_le_pow_right₀ hD (by omega)
    calc
      _ = (∑ a ∈ Finset.range i, (w i * D^2) * E a) + w i * E i := by
        rw [mul_add, ← mul_assoc, Finset.mul_sum, add_comm]
      _ ≤ (∑ a ∈ Finset.range i, w a * E a) + w i * E i := by
        refine add_le_add_left ?_ (w i * E i)
        refine Finset.sum_le_sum fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        exact mul_le_mul_of_nonneg_right (hCoeff a ha') (hE a (ha'.le.trans hi))
      _ = ∑ a ∈ Finset.range (i+1), w a * E a := (Finset.sum_range_succ _ _).symm
      _ ≤ stationWaveWeight D j E := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hi))
          (fun a ha _ => ?_)
        exact mul_nonneg (hw a) (hE a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))
  calc
    |stationWaveWeight D j R| ≤ ∑ i ∈ Finset.range (j+1), |w i * R i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (j+1), w i * |R i| :=
      Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ _i ∈ Finset.range (j+1), B * stationWaveWeight D j E := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ w i * (B * (E i + D^2 * ∑ a ∈ Finset.range i, E a)) :=
          mul_le_mul_of_nonneg_left (hR i hi') (hw i)
        _ = B * (w i * (E i + D^2 * ∑ a ∈ Finset.range i, E a)) := mul_left_comm _ _ _
        _ ≤ B * stationWaveWeight D j E := mul_le_mul_of_nonneg_left (hPrefix i hi') hB
    _ = B * ((j:ℝ)+1) * stationWaveWeight D j E := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ac_rfl


end QG.Scalar.Measurements.Stations
