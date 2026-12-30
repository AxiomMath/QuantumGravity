import QG.ScalarModel.WordArray
import Mathlib.Tactic.Module

/-! Separate column errors for an operator sandwich. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The exterior errors are priced at the middle operator norm, and the
middle error is priced at the square of the exterior norm bound. -/
theorem newton_sandwich_price {H : Hilbert} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {E T : Op H} {s t : ℝ} {u : H.E} {δ ε : ℝ}
    (hE : ‖E‖ ≤ A) (hs : |s| ≤ A) (hT : ‖T‖ ≤ C)
    (he : ‖E u - s • u‖ ≤ δ) (ht : ‖T u - t • u‖ ≤ ε) :
    ‖(E * T * E) u - (s ^ 2 * t) • u‖ ≤ 2 * A * C * δ + 3 * A ^ 2 * ε := by
  let e := E u - s • u
  let τ := T u - t • u
  have hε : 0 ≤ ε := (norm_nonneg _).trans ht
  have hBoundE (v : H.E) : ‖E v‖ ≤ A * ‖v‖ :=
    (E.le_opNorm v).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have hBoundT (v : H.E) : ‖T v‖ ≤ C * ‖v‖ :=
    (T.le_opNorm v).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have hS (v : H.E) : ‖s • v‖ ≤ A * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
  have heU : ‖e‖ ≤ 2 * A * ‖u‖ := calc
    _ ≤ ‖E u‖ + ‖s • u‖ := norm_sub_le _ _
    _ ≤ A * ‖u‖ + A * ‖u‖ := add_le_add (hBoundE u) (hS u)
    _ = _ := by ring
  have htU : |t| * ‖u‖ ≤ C * ‖u‖ + ε := calc
    _ = ‖t • u‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖T u - τ‖ := by simp [τ]
    _ ≤ ‖T u‖ + ‖τ‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (hBoundT u) ht
  have hte : |t| * ‖e‖ ≤ C * δ + 2 * A * ε := by
    have hbase := mul_le_mul_of_nonneg_left he hC
    by_cases hsmall : |t| ≤ C
    · exact ((mul_le_mul_of_nonneg_right hsmall (norm_nonneg e)).trans hbase).trans
        (le_add_of_nonneg_right (by positivity))
    · have hgap : (|t| - C) * ‖u‖ ≤ ε := by rw [sub_mul]; linarith only [htU]
      have hgap' := mul_le_mul_of_nonneg_left heU (sub_nonneg.mpr (le_of_not_ge hsmall))
      calc
        |t| * ‖e‖ = C * ‖e‖ + (|t| - C) * ‖e‖ := by ring
        _ ≤ C * δ + (|t| - C) * (2 * A * ‖u‖) := add_le_add hbase hgap'
        _ = C * δ + 2 * A * ((|t| - C) * ‖u‖) := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap (by positivity))
  have hSplit :
      (E * T * E) u - (s ^ 2 * t) • u = E (T e) + s • E τ + (s * t) • e := by
    change E (T (E u)) - (s ^ 2 * t) • u = _
    simp only [e, τ, map_sub, ContinuousLinearMap.map_smul_of_tower]
    module
  have hFirst : ‖E (T e)‖ ≤ A * (C * δ) :=
    (hBoundE _).trans (mul_le_mul_of_nonneg_left
      ((hBoundT _).trans (mul_le_mul_of_nonneg_left he hC)) hA)
  have hSecond : ‖s • E τ‖ ≤ A * (A * ε) :=
    (hS _).trans (mul_le_mul_of_nonneg_left
      ((hBoundE _).trans (mul_le_mul_of_nonneg_left ht hA)) hA)
  have hThird : ‖(s * t) • e‖ ≤ A * (C * δ + 2 * A * ε) := by
    rw [← smul_smul]
    refine (hS _).trans (mul_le_mul_of_nonneg_left ?_ hA)
    rwa [norm_smul, Real.norm_eq_abs]
  rw [hSplit]
  refine ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hFirst hSecond)) hThird)).trans_eq ?_
  ring

end QG.Scalar.Fields
