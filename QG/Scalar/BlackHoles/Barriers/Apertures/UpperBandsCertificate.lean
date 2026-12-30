import QG.Scalar.BlackHoles.Barriers.Apertures.UpperBands

/-! Kernel-checked integer quotas for the degree-seven through seventeen bounds. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null

namespace QG.Scalar.Barriers.UpperBands

set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem derivative_first (k : ℕ) (h₀ : 7 ≤ k) (h₁ : k ≤ 9) :
    0 < derivativeFrom k 0 radialCells := by
  interval_cases k <;> decide +kernel

private theorem power7 : sumBudget .power 7 192 = 624226401755 := by decide +kernel
private theorem power8 : sumBudget .power 8 192 = 5733635562 := by decide +kernel
private theorem power9 : sumBudget .power 9 192 = 9522443 := by decide +kernel

private theorem entropy7 : sumBudget .entropy 7 192 = 19010980996716 := by decide +kernel
private theorem entropy8 : sumBudget .entropy 8 192 = 342443161488 := by decide +kernel
private theorem entropy9 : sumBudget .entropy 9 192 = 192243134244 := by decide +kernel

private theorem grouped_sector (b : ℕ → ℕ) :
    (∑ l ∈ Finset.Icc 7 17, (2*l+1)*b (group l)) =
      15*b 7 + 17*b 8 + 243*b 9 := by
  have h : Finset.Icc (7 : ℕ) 17 = {7,8,9,10,11,12,13,14,15,16,17} := by decide +kernel
  rw [h]
  norm_num [Finset.sum_insert, group]
  omega

private theorem sector_eq (e : Rate) :
    sectorBudget e =
      15*sumBudget e 7 192 + 17*sumBudget e 8 192 + 243*sumBudget e 9 192 :=
  grouped_sector (fun k => sumBudget e k 192)

private theorem power_budget_check : 3*sectorBudget .power < 30720000000000 := by
  rw [sector_eq, power7, power8, power9]
  decide +kernel

private theorem entropy_budget_check : 3*sectorBudget .entropy < 3072000000000000 := by
  rw [sector_eq, entropy7, entropy8, entropy9]
  decide +kernel

theorem power_lt (F : Barrier) :
    rate F (fun z r => z*r) < ENNReal.ofReal (4/10^14) :=
  power_lt_of_checks F derivative_first power_budget_check

theorem entropy_lt (F : Barrier) :
    rate F (fun _ r => boson r) < ENNReal.ofReal (4/10^12) :=
  entropy_lt_of_checks F derivative_first entropy_budget_check

end QG.Scalar.Barriers.UpperBands
