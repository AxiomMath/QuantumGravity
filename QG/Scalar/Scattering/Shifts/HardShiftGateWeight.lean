import QG.Scalar.Scattering.LowerClock.LowerClockGateSummable
import QG.Scalar.Scattering.Shifts.HardShiftSectionNorm

/-! The Gaussian occupation cut pays the square-root hard-shift price
with the exact raising coefficient. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem hardShiftCartesianPrice_eq (c : Constants) {D : ℝ} (hD : 0 ≤ D) :
    hardShiftCartesianPrice c D = hardShiftCartesianPrice c 1 * D := by
  simp only [hardShiftCartesianPrice, hardShiftSectionPrice, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD,
    ENNReal.ofReal_one, mul_one]
  ring

theorem lowerClock_summable_shiftGate (c : Constants) (B : ℝ) (hB : 0 < B) :
    Summable (fun n : ℕ => RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
      Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n))) := by
  let q := 2 * (Fintype.card Component : ℝ)
  let C := (2 : ℝ)^5 * (Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass)
  have hq : 0 < q := by
    have : 0 < Fintype.card Component := Fintype.card_pos
    dsimp only [q]
    positivity
  have hs : Summable (fun n : ℕ => q^n * Real.exp (-((n : ℝ)+2)^2 / 2)) := by
    apply Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat
    refine eventually_atTop.2 ⟨⌈2 * (Real.log q + 1)⌉₊, fun n hn => ?_⟩
    have hn' := (Nat.le_ceil (2 * (Real.log q + 1))).trans (Nat.cast_le.mpr hn)
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_log hq, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  refine (hs.mul_left C).of_nonneg_of_le (fun n => by unfold RadialForms.coefficient; positivity) ?_
  intro n
  have hD := (gateActiveCap_pos (c := c) hB n).le
  have hc : (Fintype.card (Spins n) : ℝ) = (Fintype.card Component : ℝ)^n := by simp [Spins]
  have hP : Real.sqrt (hardShiftCartesianPrice c (gateActiveCap c B n)) ≤
      Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass *
        Real.exp (-((n : ℝ)+2)^2/2) := by
    rw [hardShiftCartesianPrice_eq c hD, Real.sqrt_mul (hardShiftCartesianPrice_nonneg c 1)]
    calc
      _ ≤ Real.sqrt (hardShiftCartesianPrice c 1) *
          Real.sqrt (c.mass * Real.exp (-((n : ℝ)+2)^2)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) (Real.sqrt_nonneg _)
      _ = _ := by
        have he : Real.sqrt (Real.exp (-((n : ℝ)+2)^2)) =
            Real.exp (-((n : ℝ)+2)^2/2) := by
          apply (Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le).2
          rw [pow_two (Real.exp _), ← Real.exp_add]
          congr 1
          ring
        rw [Real.sqrt_mul (planck_pos c).le, he, mul_assoc]
  calc
    _ ≤ ((2 : ℝ)^(2+3+n) * (Fintype.card (Spins n) : ℝ)) *
        (Real.sqrt (hardShiftCartesianPrice c 1) * Real.sqrt c.mass *
          Real.exp (-((n : ℝ)+2)^2/2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (coefficient_le_exp_count 2 3 n) (by positivity))
        hP (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [hc, pow_add]; unfold C q; rw [mul_pow]; ring

end QG.Scalar.Scattering
