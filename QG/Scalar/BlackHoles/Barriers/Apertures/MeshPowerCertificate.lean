import QG.Scalar.BlackHoles.Barriers.Apertures.MeshPowerIntegral

/-! Kernel checks of the five weighted retained-row budgets. -/

noncomputable section

open QG.ScalarModel.BH

namespace QG.Scalar.Barriers.MeshPower

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem rowBudget0 : sumBudget 0 (384 / stride 0) ≤ rowQuota 0 := by decide +kernel

private theorem rowBudget1 : sumBudget 1 (384 / stride 1) ≤ rowQuota 1 := by decide +kernel

private theorem rowBudget2 : sumBudget 2 (384 / stride 2) ≤ rowQuota 2 := by decide +kernel

private theorem rowBudget3 : sumBudget 3 (384 / stride 3) ≤ rowQuota 3 := by decide +kernel

private theorem rowBudget4 : sumBudget 4 (384 / stride 4) ≤ rowQuota 4 := by decide +kernel

theorem rowBudget_check (k : ℕ) (hk : k ≤ 4) :
    sumBudget k (384 / stride k) ≤ rowQuota k := by
  interval_cases k
  · exact rowBudget0
  · exact rowBudget1
  · exact rowBudget2
  · exact rowBudget3
  · exact rowBudget4

end QG.Scalar.Barriers.MeshPower

namespace QG.Scalar.Barriers

/-- A power bound from the retained mesh and the angular and frequency tails. -/
theorem alpha_mesh_lt (F : Barrier) : alpha F < 1/3100 := by
  have h := MeshPower.retainedAlpha_le_of_checks F MeshPower.rowBudget_check
  have hu := (alpha_retained_bounds F).2
  have hnum : MeshPower.fraction (25 * 510632021462) MeshPower.normalDen +
      (71/10^15 : ℝ) < 1/3100 := by
    norm_num [MeshPower.fraction, MeshPower.normalDen, MeshPower.budgetScale]
  linarith only [h, hu, hnum]

end QG.Scalar.Barriers
