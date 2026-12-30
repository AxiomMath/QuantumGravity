import QG.Scalar.Fields.Newton.Activation.NewtonActivationLeg

/-! The three soft-leg weights are eventually one on a moving positive radius. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open Canonical.CellRegion
open private softAverageWeight from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

theorem newton_soft_plateau (F : Profiles) {j : ℕ → ℕ} {u : ℕ → ℝ} {v : ℝ}
    (hj : Tendsto j atTop atTop) (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) :
    ∀ᶠ n in atTop, F.lambda (j n) (u n) = 1 ∧ theta F (j n) (u n) = 1 ∧
      softAverageWeight (j n) (u n) = 1 := by
  have hv₂ : 0 < v / 2 := half_pos hv
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have hLog : Tendsto (fun n => Real.log (j n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hjR
  have hExp : Tendsto (fun n => Real.exp ((j n : ℝ) ^ 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hjR)
  have hBand : Tendsto (fun n => 8 * (j n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hjR).const_mul_atTop (by norm_num)
  filter_upwards [hj.eventually_ge_atTop 3,
    hu.eventually (eventually_gt_nhds (half_lt_self hv)),
    hu.eventually (eventually_lt_nhds (show v < v + 1 by linarith)),
    hjR.eventually_ge_atTop (max (v / 2)⁻¹ (2 * (v + 1))),
    hLog.eventually_ge_atTop (max 1 (-4 * Real.log (v / 2))),
    hExp.eventually_ge_atTop (2 / (v / 2)),
    hBand.eventually_ge_atTop (max 1 (Real.log (v + 1)))]
    with n hj₃ huLo huHi hjSize hjLog hjExp hjBand
  have hu₀ := hv₂.trans huLo
  have hj₀ : 0 < (j n : ℝ) := by exact_mod_cast (show 0 < j n by omega)
  refine ⟨F.lambdaCore (j n) hj₃ (u n) ⟨?_, ?_⟩, ?_, ?_⟩
  · have h : (1 : ℝ) / (v / 2) ≤ (j n : ℝ) := by
      rw [one_div]
      exact (le_max_left _ _).trans hjSize
    rw [← one_div]
    apply le_trans _ huLo.le
    exact (div_le_iff₀ hj₀).mpr (by simpa only [mul_comm (v / 2)] using (div_le_iff₀ hv₂).mp h)
  · exact huHi.le.trans ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      (by simpa only [mul_comm (v + 1)] using (le_max_right ((v / 2)⁻¹) _).trans hjSize))
  · have hStep : 2 ≤ u n * Real.exp ((j n : ℝ) ^ 4) := by
      calc
        _ ≤ Real.exp ((j n : ℝ) ^ 4) * (v / 2) := (div_le_iff₀ hv₂).mp hjExp
        _ ≤ _ := by
          rw [mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_right huLo.le (Real.exp_pos _).le
    have hBand₀ : 0 ≤ 8 * (j n : ℝ) ^ (3 / 4 : ℝ) := zero_le_one.trans ((le_max_left _ _).trans hjBand)
    have hTurn : (Real.log (u n) - 8 * (j n : ℝ) ^ (3 / 4 : ℝ)) /
        (8 * (j n : ℝ) ^ (3 / 4 : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ((Real.log_le_log hu₀ huHi.le).trans ((le_max_right _ _).trans hjBand))) hBand₀
    rw [theta, ite_eq_right (not_le.mpr hu₀), bandScale, Real.log_exp, F.stepUpper _ hStep]
    dsimp only
    rw [F.turnLower _ hTurn, Real.cos_zero, one_mul]
  · have hLog₀ : 0 < Real.log (j n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hjLog)
    have hLower : -(1 / 4 : ℝ) ≤ Real.log (u n) / Real.log (j n : ℝ) := by
      apply (le_div_iff₀ hLog₀).mpr
      have h₁ := (le_max_right 1 _).trans hjLog
      have h₂ := Real.log_le_log hv₂ huLo.le
      linarith
    rw [softAverageWeight, ite_eq_right (not_le.mpr hu₀)]
    exact Real.smoothTransition.one_of_one_le (by linarith)

end QG.Scalar.Fields
