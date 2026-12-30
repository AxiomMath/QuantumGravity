import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCount
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationQuadratic
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationStage
import QG.Scalar.Fields.Newton.Readings.HighScalar

/-! The paid stage costs remain subpower after summing a calibration bank. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel (Constants subpower)
open Fields (highStageRate high_stage_price high_subpower_log high_subpower_mono)
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (Calibration Table)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}
  {L : ℕ → ℝ} {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
  {power : ℕ}

/-- The sum of the paid nonnegative costs at the installed dyads is
subpower in the common scale, including when the bank is empty. -/
theorem orbit_calibration_thin_budget (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop) (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old price j ≤ |rate j|)
    (hStage : ∀ j : ℕ, (j : ℝ) ≤ price j 0) (i : ℕ) (K : ℕ → ℝ)
    (hK : ∀ j, 0 ≤ K j ∧ K j ≤ price j 0) :
    subpower atTop L (fun n => ∑ d ∈ orbitCalibrationBank W first i (L n),
      K (W.stage ((2 : ℝ)^d))) 0 := by
  let B (n : ℕ) := orbitCalibrationBank W first i (L n)
  let S (d : ℕ) := K (W.stage ((2 : ℝ)^d))
  have hSquare : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hL
  have hUpper : ∀ᶠ n in atTop, L n ^ 2 ≤ (L n) ^ (32 : ℝ) := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hCard : subpower atTop (Real.log ∘ L) (fun n => ((B n).card : ℝ)) 0 := by
    refine orbit_calibration_count cal i hL (high_subpower_mono
      (high_stage_price hw hRate hL hSquare hUpper 0) (.of_forall fun n => ?_))
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hStage _
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ d ∈ B n, S d ≤ Real.log (L n) ^ ε := by
    apply orbit_calibration_uniform B
    intro φ hφ d hd
    have hPrice := (orbit_calibration_stage_price cal (hL.comp hφ) hd hw hRate 0).1
    filter_upwards [hPrice ε hε] with n hn
    exact (hK _).2.trans ((le_abs_self _).trans (by
      simpa only [Function.comp_apply, zero_add] using hn))
  apply high_subpower_log hL
  intro ε hε
  have hHalf := half_pos hε
  have hLog := Real.tendsto_log_atTop.comp hL
  filter_upwards [hUniform (ε / 2) hHalf, hCard (ε / 2) hHalf,
    hLog.eventually_gt_atTop 0] with n hn hc hl
  change 0 < Real.log (L n) at hl
  simp only [Function.comp_apply, zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hc
  change |∑ d ∈ B n, S d| ≤ (Real.log (L n)) ^ (0 + ε)
  rw [abs_of_nonneg (Finset.sum_nonneg fun d _ => (hK (W.stage ((2 : ℝ)^d))).1), zero_add]
  calc
    _ ≤ ∑ _d ∈ B n, Real.log (L n) ^ (ε / 2) := Finset.sum_le_sum hn
    _ = ((B n).card : ℝ) * Real.log (L n) ^ (ε / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.log (L n) ^ (ε / 2) * Real.log (L n) ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hl.le _)
    _ = _ := by rw [← Real.rpow_add hl, add_halves]

end QG.Scalar.Dynamics.Einstein
