import QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry

/-! Graph bounds and tail error for the bounded-energy part of the third variation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral
open private turn_graph_tail from QG.Scalar.Laboratory.Newton.Shear.NewtonTurnEntry
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- Cutting at shifted energy `r` gives graph bounds of orders `p` and `16`
on the retained vector. The discarded norm is paid by the input order `m`. -/
theorem newton_third_cut {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p m r A : ℝ} (hp : 16 ≤ p) (hm : 0 ≤ m) (hr : 1 ≤ r) {z : H.E}
    (hz : E.graphBound m z A) :
    ∃ u : H.E, E.graphBound p u (r^p * A) ∧ E.graphBound 16 u (r^p * A) ∧
      ‖z - u‖ ≤ (r^m)⁻¹ * A := by
  have hCut : 0 ≤ r - 1 := sub_nonneg.mpr hr
  have hShift : 1 + (r - 1) = r := by ring
  have hp₀ : 0 ≤ p := (by norm_num : (0 : ℝ) ≤ 16).trans hp
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hzNorm : ‖z‖ ≤ A := by
    obtain ⟨v, hv, hvN⟩ := hz
    exact (powerExpansive hE hm hv).trans hvN
  let u := E.P (Iic (r - 1)) z
  obtain ⟨v, hv, hvN⟩ := newton_projected_power hE hp₀ hCut z
  have hPrice : ‖v‖ ≤ r^p * A := by
    rw [hShift] at hvN
    exact hvN.trans (mul_le_mul_of_nonneg_left hzNorm (Real.rpow_nonneg hr₀.le p))
  obtain ⟨w, hw, hwN⟩ := powerMono hE hp hv
  refine ⟨u, ⟨v, hv, hPrice⟩, ⟨w, hw, hwN.trans hPrice⟩, ?_⟩
  have hTail : z - u = E.P (Ioi (r - 1)) z := by
    simpa only [u, compl_Iic] using
      (eq_sub_of_add_eq' (outer_projection_compl E (measurableSet_Iic (a := r - 1)) z)).symm
  rw [hTail]
  refine turn_graph_tail hm hCut ?_ hz
  rw [hShift, mul_right_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr₀ m).ne', one_mul]

end QG.Scalar.Laboratory
