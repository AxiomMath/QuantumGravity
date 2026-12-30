import QG.Scalar.Fields.Newton.Evolution.HighNearScale

/-! Selecting the fixed-order prices before choosing the trial.  The
logarithmic estimate also pays the quadratic propagation on signed dates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Scalar.Integration.RegisteredContinuation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Stage j pays for the original rate and all graph orders through j. -/
def highStageRate (old : ℕ → ℝ) (price : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (2 + |old j| + ∑ p ∈ Finset.range (j+1), |price j p|)^(j+1)

private theorem high_stage_base (old : ℕ → ℝ) (price : ℕ → ℕ → ℝ) (j : ℕ) :
    let H := 2 + |old j| + ∑ p ∈ Finset.range (j+1), |price j p|
    1 ≤ H ∧ |old j| ≤ H ∧ ∀ p ≤ j, |price j p| ≤ H := by
  intro H
  have hsum : 0 ≤ ∑ p ∈ Finset.range (j+1), |price j p| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := le_add_of_nonneg_right (a := 2 + |old j|) hsum
  refine ⟨le_trans (by linarith [abs_nonneg (old j)]) h,le_trans (by linarith) h,?_⟩
  intro p hp
  exact (Finset.single_le_sum (f := fun k => |price j k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hp))).trans (le_add_of_nonneg_left (by positivity))

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {W : Windows} {first : ℕ}
    {price : ℕ → ℕ → ℝ}

/-- The original fitted placement and the opening and reset estimates
use the very same windows. -/
theorem high_stage_windows
    (hw : WindowTests E (newtonWindowCost cost rate) W first)
    (h : ∀ j, highStageRate old price j ≤ |rate j|) :
    WindowTests E (newtonWindowCost cost old) W first := by
  intro r hr
  refine ⟨le_trans ?_ (hw r hr).1,(hw r hr).2⟩
  let j := W.stage r
  obtain ⟨ha,hb,_⟩ := high_stage_base old price j
  have hh : |old j| ≤ |rate j| :=
    hb.trans ((le_self_pow₀ ha (Nat.succ_ne_zero j)).trans (h j))
  exact max_le_max le_rfl (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity)))

/-- Any sequence of meeting radii has all its fixed-order constants
bounded by every positive power of log L. -/
theorem high_stage_price (hw : WindowTests E (newtonWindowCost cost rate) W first)
    (h : ∀ᶠ j in atTop, highStageRate old price j ≤ |rate j|)
    {L r : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hr : Tendsto r atTop atTop)
    (hR : ∀ᶠ n in atTop, r n ≤ (L n)^(32:ℝ)) (p : ℕ) :
    subpower atTop (fun n => Real.log (L n)) (fun n => price (W.stage (r n)) p) 0 := by
  intro ξ hξ
  have hj := W.unbounded.comp hr
  have hj' : Tendsto (fun n => (W.stage (r n):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  filter_upwards [hj.eventually h,hj.eventually_ge_atTop p,hj'.eventually_ge_atTop (2/ξ),
      hL.eventually_gt_atTop 0,hr.eventually_ge_atTop ((2:ℝ)^first),hR,
      (Real.tendsto_log_atTop.comp hL).eventually_ge_atTop 32]
    with n hp hjn hOrder hl hFirst hu hLog
  let j := W.stage (r n)
  let H := 2 + |old j| + ∑ u ∈ Finset.range (j+1), |price j u|
  obtain ⟨hOne,_,hB⟩ := high_stage_base old price j
  have hPos : 0 < Real.log (L n) := lt_of_lt_of_le (by norm_num) hLog
  have hExp : Real.exp ((j+1:ℝ)*(1+|rate j|)) ≤ (L n)^(32:ℝ) :=
    (le_max_right _ _).trans ((hw (r n) hFirst).1.trans hu)
  have hPower : H^(j+1) ≤ Real.log (L n)^2 := by
    have hUpper := Real.log_le_log (Real.exp_pos _) hExp
    rw [Real.log_exp,Real.log_rpow hl] at hUpper
    refine hp.trans ((le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ (j+1:ℝ))).trans
        (hUpper.trans ?_)))
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hLog hPos.le
  have hexp : 2 ≤ ξ * ((j+1:ℕ):ℝ) := by
    rw [Nat.cast_succ,mul_comm]
    exact (div_le_iff₀ hξ).mp (hOrder.trans (le_add_of_nonneg_right zero_le_one))
  rw [zero_add]
  refine (hB p hjn).trans ?_
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero j) (Real.rpow_nonneg hPos.le _)
  rw [← Real.rpow_mul_natCast hPos.le]
  refine hPower.trans ?_
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hLog) hexp

end QG.Scalar.Fields
