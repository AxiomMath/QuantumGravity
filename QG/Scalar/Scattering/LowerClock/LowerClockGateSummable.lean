import QG.Scalar.Scattering.LowerClock.LowerClockGateBudget
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The Gaussian count gate pays the exact lift coefficient and spin count. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem lowerClock_exp_gauss_summable {q : ℝ} (hq : 0 < q) :
    Summable (fun n : ℕ => q^n * Real.exp (-((n : ℝ)+2)^2)) := by
  apply Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat
  refine eventually_atTop.2 ⟨⌈Real.log q + 1⌉₊, fun n hn => ?_⟩
  have hn' := (Nat.le_ceil (Real.log q + 1)).trans (Nat.cast_le.mpr hn)
  rw [Real.norm_of_nonneg (by positivity), ← Real.exp_log hq, ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') (Nat.cast_nonneg (α := ℝ) n),
    Nat.cast_nonneg (α := ℝ) n]

theorem lowerClock_summable_gate_weight (c : Constants) (B : ℝ) (hB : 0 < B) :
    Summable (fun n : ℕ => (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) := by
  let q := 2 * (Fintype.card Component : ℝ)
  have hcard : 0 < Fintype.card Component := Fintype.card_pos
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ((lowerClock_exp_gauss_summable hq).mul_left c.mass).of_nonneg_of_le
    (fun n => by positivity [(gateActiveCap_pos (c := c) hB n).le]) ?_
  intro n
  have hc : (Fintype.card (Spins n) : ℝ) = (Fintype.card Component : ℝ)^n := by
    simp [Spins]
  rw [hc, ← mul_pow]
  calc
    _ ≤ q^n * (c.mass * Real.exp (-((n : ℝ)+2)^2)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = _ := by ring

theorem lowerClock_summable_lift_gate (c : Constants) (B : ℝ) (hB : 0 < B) (r s : ℕ) :
    Summable (fun n : ℕ => RadialForms.coefficient r s n * (Fintype.card (Spins n) : ℝ) *
      gateActiveCap c B n) := by
  refine ((lowerClock_summable_gate_weight c B hB).mul_left ((2 : ℝ)^(r+s))).of_nonneg_of_le
    (fun n => by unfold RadialForms.coefficient; positivity [(gateActiveCap_pos (c := c) hB n).le]) ?_
  intro n
  rw [show (2 : ℝ)^(r+s) * ((2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) =
      (2 : ℝ)^(r+s+n) * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (coefficient_le_exp_count r s n) (by positivity))
    (gateActiveCap_pos (c := c) hB n).le

end QG.Scalar.Scattering
