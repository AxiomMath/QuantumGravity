import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
import QG.Scalar.Scattering.Collision.Generators.Core

/-! Active-energy caps from the ordinary and clipped-square shell supports. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Scalar.Fields
open QG.Scalar.Scattering (boundedEnergy_iff)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private shell_event_fixed_iff from QG.Scalar.Dynamics.Einstein.MarkedWords.CutStoneLocal
open private impulseActiveObservable impulseActiveWeight
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph

set_option autoImplicit false

/-- Restricting the ordinary energy to the active legs preserves the cap. -/
theorem probeActive_energy {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {D : ℝ} {v : completedHilbert.E} (hv : ShiftCap c D v) :
    (impulseActiveEnergy completedSectors c.hbar hV).P (Iic D) v = v := by
  have hEnergy := (boundedEnergy_iff (x := base c) D v).mp hv
  apply (shell_event_fixed_iff (impulseActiveObservable c.hbar hV) measurableSet_Iic v).mpr
  intro n
  filter_upwards [hEnergy n] with k hk hNZ
  have hTotal : (freeTotal c.hbar k).1 ≤ D := le_of_not_gt fun h => hNZ (hk h)
  change (∑ i, impulseActiveWeight c.hbar V (k i)) ≤ D
  refine le_trans ?_ hTotal
  rw [freeTotal_time]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k i ∈ V
  · rw [impulseActiveWeight, indicator_of_mem hi]
  · rw [impulseActiveWeight, indicator_of_notMem hi]
    exact mul_nonneg c.quantum.le (norm_nonneg _)

/-- On an active region with a positive lower energy edge inside the shear
ball, the clipped square cap bounds the active linear energy. -/
theorem probeActive_square {c : Constants} {V : Set Space3} (hV : MeasurableSet V)
    {Q : ℝ} (hQ : 0 < Q) (hLow : ∀ k ∈ V, Q⁻¹ ≤ c.hbar*‖k‖ ∧ ‖k‖ ≤ 2)
    {S : ℝ} {v : completedHilbert.E} (hs : SquareCap c S v) :
    (impulseActiveEnergy completedSectors c.hbar hV).P (Iic (Q*S)) v = v := by
  apply (shell_event_fixed_iff (impulseActiveObservable c.hbar hV) measurableSet_Iic v).mpr
  intro n
  filter_upwards [(shell_event_fixed_iff (clippedSquare c.hbar) measurableSet_Iic v).mp hs n]
    with k hk hNZ
  have hSquare : (clippedSquare c.hbar).value n k ≤ S := hk hNZ
  change (∑ i, impulseActiveWeight c.hbar V (k i)) ≤ Q*S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hSquare hQ.le)
  change (∑ i, impulseActiveWeight c.hbar V (k i)) ≤ Q*(∑ i, clippedSquareLeg c.hbar (k i))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : k i ∈ V
  · obtain ⟨hEdge, hBall⟩ := hLow (k i) hi
    rw [impulseActiveWeight, indicator_of_mem hi, clippedSquareLeg, ite_eq_left hBall]
    let e := c.hbar * ‖k i‖
    have hUnit : 1 ≤ Q*e :=
      (mul_inv_cancel₀ hQ.ne').symm.le.trans (mul_le_mul_of_nonneg_left hEdge hQ.le)
    calc
      e = 1*e := (one_mul _).symm
      _ ≤ (Q*e)*e := mul_le_mul_of_nonneg_right hUnit (mul_nonneg c.quantum.le (norm_nonneg _))
      _ = Q*e^2 := by rw [pow_two, mul_assoc]
  · rw [impulseActiveWeight, indicator_of_notMem hi, clippedSquareLeg]
    split <;> positivity

end QG.Scalar.Dynamics.Radiation
