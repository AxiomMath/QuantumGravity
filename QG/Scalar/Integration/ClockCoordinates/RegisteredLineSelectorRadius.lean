import QG.Scalar.Fields.Occupation.SelectorWeight

/-! The physical selector weight is sublogarithmic. -/

open Asymptotics Filter

namespace QG.Scalar.Integration.RegisteredClockBlocks

open Fields

/-- The selector weight grows strictly slower than the logarithm of the energy. -/
theorem selectorWeight_isLittleO_log : selectorWeight =o[atTop] Real.log := by
  have hconst : (fun _ : ℝ => 2 + Real.log 2) =o[atTop] Real.log :=
    (isLittleO_const_id_atTop (2 + Real.log 2)).comp_tendsto Real.tendsto_log_atTop
  have hloglog : (fun a : ℝ => Real.log (Real.log a)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [(hconst.add hloglog).bound hε,
    eventually_ge_atTop (Real.exp (Real.exp 1)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2)] with a hbound ha hloga
  have haPos : 0 < a := (Real.exp_pos _).trans_le ha
  have harg : Real.exp (Real.exp 1) + a ≤ 2 * a := by linarith
  have hinner := Real.log_le_log (by positivity : 0 < Real.exp (Real.exp 1) + a) harg
  rw [Real.log_mul (by norm_num) haPos.ne'] at hinner
  have hinnerPos : 0 < Real.log (Real.exp (Real.exp 1) + a) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le
      (le_add_of_nonneg_right haPos.le))
  have houter := Real.log_le_log hinnerPos (show
    Real.log (Real.exp (Real.exp 1) + a) ≤ 2 * Real.log a by linarith)
  have hlogaPos : 0 < Real.log a := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hloga
  rw [Real.log_mul (by norm_num) hlogaPos.ne'] at houter
  rw [Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3).trans (selectorWeight_lower a))]
  calc
    selectorWeight a ≤ (2 + Real.log 2) + Real.log (Real.log a) := by
      rw [selectorWeight_eq haPos.le]
      linarith
    _ ≤ ‖(2 + Real.log 2) + Real.log (Real.log a)‖ := le_abs_self _
    _ ≤ ε * ‖Real.log a‖ := hbound

end QG.Scalar.Integration.RegisteredClockBlocks
