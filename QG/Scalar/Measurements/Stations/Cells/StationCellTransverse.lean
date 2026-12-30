import QG.Scalar.Measurements.Stations.Cells.StationCellEvaluation

/-! Remove the width normalization from the angularly evaluated wave recurrence. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Interval

namespace QG.Scalar.Measurements.Stations.StationCellWave

set_option autoImplicit false

variable (W : StationCellWave) (f : ℝ → ℝ) (a : ℝ)

/-- The evaluated jet with the order-dependent width factor removed. -/
def transverse (j : ℕ) (x : ℝ) :=
  W.evalJet f a j x / W.width ^ j

/-- The potential term formed from the transverse jets. -/
def potentialLoad (j : ℕ) (x : ℝ) :=
  W.jac x * ∑ i : Fin (j + 1), (j.choose i.val : ℝ) *
    ((W.potential (j - i.val) false x + a * W.potential (j - i.val) true x) *
      W.transverse f a i.val x)

theorem transverse_zero : W.transverse f a 0 = f := by
  funext x
  simp [transverse, W.evalJet_zero f a]

/-- Every term of the evaluated load has the same total power of the width. -/
theorem evalLoad_scaled (hw : 0 < W.width) (j : ℕ) :
    W.evalLoad f a j = fun x => W.width ^ (j + 2) * W.potentialLoad f a j x := by
  funext x
  have hJet (i : ℕ) : W.evalJet f a i x = W.width ^ i * W.transverse f a i x := by
    unfold transverse
    field_simp [hw.ne']
  unfold evalLoad potentialLoad
  rw [mul_left_comm (W.width ^ (j + 2)) (W.jac x)]
  apply congrArg (fun t : ℝ => W.jac x * t)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ j + 2 := (Nat.le_of_lt_succ i.isLt).trans (by omega)
  have hPower : W.width ^ (j + 2 - i.val) * W.width ^ i.val = W.width ^ (j + 2) := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  rw [hJet i.val, ← hPower]
  ring

/-- The width factors in the recurrence give reciprocal-width differentiation
and width-weighted integration on the scaled coordinate. -/
theorem transverse_succ (hw : 0 < W.width) (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hD : ∀ k, DifferentiableAt ℝ (W.jet f j k) x)
    (hC : ∀ k, ContinuousOn (W.load f j k) (Icc (-(1 / 2 : ℝ)) (1 / 2))) :
    W.transverse f a (j + 1) x =
      (-(1 / 2 : ℝ)) * (W.rate x / W.width) * deriv (W.transverse f a j) x +
        (W.width / 2) * ∫ y in (-(1 / 2 : ℝ))..x, W.potentialLoad f a j y := by
  have hDeriv : deriv (W.transverse f a j) x = deriv (W.evalJet f a j) x / W.width ^ j := by
    unfold transverse
    exact deriv_div_const (W.width ^ j)
  change W.evalJet f a (j + 1) x / W.width ^ (j + 1) = _
  rw [W.evalJet_succ f a j hx hD hC, W.evalLoad_scaled f a hw j,
    intervalIntegral.integral_const_mul, hDeriv]
  have hPower : W.width ^ (j + 2) = W.width ^ j * W.width * W.width := by
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ, pow_succ]
  rw [hPower, pow_succ]
  field_simp [hw.ne']

/-- The coefficient moment conditions also cancel the unscaled potential load. -/
theorem potentialLoad_zero (hw : 0 < W.width) (j : ℕ)
    (hC : ∀ k, ContinuousOn (W.load f j k) (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hM : ∀ k, k < j + 2 → W.moment f j k = 0) :
    (∫ y in (-(1 / 2 : ℝ))..(1 / 2), W.potentialLoad f a j y) = 0 := by
  have h := W.evalLoad_zero f a j hC hM
  rw [W.evalLoad_scaled f a hw j, intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hw.ne')


end QG.Scalar.Measurements.Stations.StationCellWave
