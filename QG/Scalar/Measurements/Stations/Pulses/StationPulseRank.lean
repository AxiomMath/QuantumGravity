import QG.Scalar.Measurements.Stations.Pulses.StationPulseBend
import QG.Scalar.Measurements.Stations.Pulses.StationPulseRankLog

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private pulseSharpMul from QG.Scalar.Measurements.Stations.Pulses.StationPulseMidpoint

set_option autoImplicit false

variable {α β : Type} [Fintype β]

private theorem stationPulseRank_add (A B : Matrix α β ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem stationPulseRank_sub (A B : Matrix α β ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  have hNeg : (-B).rank = B.rank := by
    rw [← neg_one_smul ℝ B]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors B (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  simpa only [sub_eq_add_neg, hNeg] using stationPulseRank_add A (-B)

variable [Fintype α]

private theorem stationPulseRank_product (A : Matrix α β ℝ) (B : Matrix β α ℝ) :
    (A * B).rank ≤ Fintype.card β :=
  (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

private theorem stationPulseRank_sub_products
    (A B C : Matrix α β ℝ) (P Q R : Matrix β α ℝ) :
    (A * P - B * Q - C * R).rank ≤ 3 * Fintype.card β := by
  have h := (stationPulseRank_sub _ _).trans
    (add_le_add ((stationPulseRank_sub _ _).trans
      (add_le_add (stationPulseRank_product A P) (stationPulseRank_product B Q)))
      (stationPulseRank_product C R))
  exact h.trans_eq (by omega)

/-- Each summand in a jet or the midpoint factors through the port axes. -/
theorem stationPulseRank (A D E : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
    let d := Fintype.card (AxisIndex β)
    (stationPulseJet A D).rank ≤ 3*d ∧
    (stationPulseJet A E + stationPulseBend A D).rank ≤ 6*d ∧
    (stationPulseMidGenerator A D).rank ≤ 3*d := by
  intro d
  let X := symplecticAdjoint A
  let Y := symplecticAdjoint D
  have hJet (V : Matrix (AxisIndex α) (AxisIndex β) ℝ) :
      (stationPulseJet A V).rank ≤ 3*d :=
    stationPulseRank_sub_products V A (A * (X * V)) X (symplecticAdjoint V) X
  have hSum : (D * (X * D) * X + A * (Y * D) * X + A * (X * D) * Y).rank ≤ 3*d := by
    have h := (stationPulseRank_add _ _).trans
      (add_le_add ((stationPulseRank_add _ _).trans
        (add_le_add (stationPulseRank_product (D * (X * D)) X)
          (stationPulseRank_product (A * (Y * D)) X)))
        (stationPulseRank_product (A * (X * D)) Y))
    exact h.trans_eq (by dsimp only [d]; omega)
  have hBend : (stationPulseBend A D).rank ≤ 3*d := by
    unfold stationPulseBend
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-(1/2):ℝ) ≠ 0))]
    exact hSum
  let L := (X * A)⁻¹ * X
  refine ⟨hJet D, ?_, ?_⟩
  · exact ((stationPulseRank_add _ _).trans (add_le_add (hJet E) hBend)).trans_eq (by omega)
  · change (D * L - symplecticAdjoint (D * L) - symplecticAdjoint L * (X * D) * L).rank ≤ 3*d
    rw [pulseSharpMul]
    exact stationPulseRank_sub_products D (symplecticAdjoint L)
      (symplecticAdjoint L * (X * D)) L (symplecticAdjoint D) L

end QG.Scalar.Measurements.Stations
