import QG.Scalar.Integration.Operations.DyadicClockMesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The physical clock gain dominates every fixed logarithmic power. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- The selected stage bound (n ≤ R^{1/(n+16)^2}) forces the physical
gain to dominate the exponential of the square root of its log radius. -/
theorem StageSchedule.dyadicGain_sqrtLog_le {A : ScheduleInputs} (S : StageSchedule A)
    (s : Schedule) (hm : s.m = S.dyadicDepth) :
    ∀ᶠ j in atTop, Real.exp (Real.sqrt (Real.log (r j))) ≤ gain s j := by
  have hi : Tendsto (fun j => (S.index (r j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (S.indexTop.comp radialDyad_tendsto)
  filter_upwards [StageSchedule.dyadicDepth_eventually S, radialDyad_tendsto.eventually S.indexEventually,
    hi.eventually_ge_atTop (Real.exp 1)] with j hIndex hStage hLarge
  let n : ℝ := S.index (r j)
  have hn : 0 < n := (Real.exp_pos _).trans_le hLarge
  have hR : 0 < r j := zero_lt_one.trans_le hStage.1
  have hBounds : (n + 16) ^ 2 ≤ Real.log (r j) := by
    have hlog : 1 ≤ Real.log n := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hLarge
    have hUpper := Real.log_le_log hn hStage.2.2.2.2
    rw [Real.log_rpow hR] at hUpper
    change Real.log n ≤ (1 / (n + 16) ^ 2) * Real.log (r j) at hUpper
    have hDiv : 1 ≤ Real.log (r j) / (n + 16) ^ 2 := by
      simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hlog.trans hUpper
    simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < (n + 16) ^ 2)).1 hDiv
  have hSqrt : n + 16 ≤ Real.sqrt (Real.log (r j)) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ n + 16)] using Real.sqrt_le_sqrt hBounds
  have hLogNonneg := Real.log_nonneg hStage.1
  rw [gain, hm, hIndex, Real.rpow_def_of_pos hR]
  apply Real.exp_le_exp.mpr
  change Real.sqrt (Real.log (r j)) ≤ Real.log (r j) * (1 / (n + 16))
  rw [mul_one_div]
  apply (le_div_iff₀ (by positivity : 0 < n + 16)).2
  calc
    _ ≤ Real.sqrt (Real.log (r j)) * Real.sqrt (Real.log (r j)) :=
      mul_le_mul_of_nonneg_left hSqrt (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hLogNonneg

/-- Each fixed logarithmic power is negligible against the actual gain on
the dyads. The bound uses the same depth that supplies the mesh. -/
theorem StageSchedule.dyadicGain_logPower {A : ScheduleInputs} (S : StageSchedule A)
    (s : Schedule) (hm : s.m = S.dyadicDepth) (p : ℕ) :
    Tendsto (fun j => (1 + Real.log (r j)) ^ p / gain s j) atTop (𝓝 0) := by
  let logR (j : ℕ) := Real.log (r j)
  let u (j : ℕ) := Real.sqrt (logR j)
  have hlog : Tendsto logR atTop atTop := Real.tendsto_log_atTop.comp radialDyad_tendsto
  have hu : Tendsto u atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hT : Tendsto (fun j => (2 : ℝ) ^ p * u j ^ (2 * p) / Real.exp (u j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.exp_neg, div_eq_mul_inv, mul_zero, mul_assoc] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*p)).comp hu).const_mul ((2 : ℝ) ^ p)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
  · exact Eventually.of_forall fun j => by
      unfold gain
      exact div_nonneg (pow_nonneg (by linarith [Real.log_nonneg (show 1 ≤ r j from one_le_pow₀ (by norm_num))]) _)
        (Real.rpow_nonneg (by unfold r; positivity) _)
  · filter_upwards [S.dyadicGain_sqrtLog_le s hm, hlog.eventually_ge_atTop 1] with j hLower hLog
    have hN : (1 + logR j) ^ p ≤ (2 : ℝ) ^ p * u j ^ (2 * p) := by
      rw [pow_mul, Real.sq_sqrt (zero_le_one.trans hLog), ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    exact (div_le_div_of_nonneg_left (by linarith [pow_nonneg (by linarith : 0 ≤ 1 + logR j) p])
      (Real.exp_pos _) hLower).trans (div_le_div_of_nonneg_right hN (Real.exp_pos _).le)

end QG.Scalar.Integration
