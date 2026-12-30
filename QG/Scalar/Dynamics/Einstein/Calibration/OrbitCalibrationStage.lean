import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank
import QG.Scalar.Fields.Newton.Spin.HighStagePrice

/-! Stage prices on a selected calibration dyad and on the enclosing scale. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel (Constants subpower)
open Fields (highStageRate high_stage_price)
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (Calibration Table)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)

set_option autoImplicit false

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L : ℕ → ℝ} {d : ℕ → ℕ}

private theorem orbit_calibration_radius_bounds (cal : Calibration c W start D first F)
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n)) :
    ∀ᶠ n in atTop, (2:ℝ)^(d n) ≤ (L n)^2 ∧ L n ≤ ((2:ℝ)^(d n))^2 := by
  filter_upwards [hd] with n hn
  obtain ⟨hFirst, _, hRange⟩ := (orbitCalibrationBank.mem cal).mp hn
  exact hRange.bounds (cal.late (d n) hFirst)

/-- Every eventual selection from the bank has divergent radius and stage. -/
theorem orbit_calibration_stage_top (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n)) :
    Tendsto (fun n => (2:ℝ)^(d n)) atTop atTop ∧
      Tendsto (fun n => W.stage ((2:ℝ)^(d n))) atTop atTop := by
  have hBounds := orbit_calibration_radius_bounds cal hd
  have hRadius : Tendsto (fun n => (2:ℝ)^(d n)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hBounds, hL.eventually_ge_atTop (a^2)] with n hn ha
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) (ha.trans hn.2)
  exact ⟨hRadius, W.unbounded.comp hRadius⟩

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {price : ℕ → ℕ → ℝ}
    {firstTest : ℕ}

/-- Each paid order is subpower at the selected dyad and at `L²`. -/
theorem orbit_calibration_stage_price (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hw : WindowTests E (newtonWindowCost cost rate) W firstTest)
    (hRate : ∀ᶠ j in atTop, highStageRate old price j ≤ |rate j|) (p : ℕ) :
    subpower atTop (Real.log ∘ L) (fun n => price (W.stage ((2:ℝ)^(d n))) p) 0 ∧
      subpower atTop (Real.log ∘ L) (fun n => price (W.stage (L n ^ 2)) p) 0 := by
  have hRadius := (orbit_calibration_stage_top cal hL hd).1
  have hSquare : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hL
  have hUpper : ∀ᶠ n in atTop, L n ^ 2 ≤ (L n)^(32:ℝ) := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hDyadUpper := (orbit_calibration_radius_bounds cal hd).mp <|
    hUpper.mono fun _ hu h => h.1.trans hu
  exact ⟨high_stage_price hw hRate hL hRadius hDyadUpper p,
    high_stage_price hw hRate hL hSquare hUpper p⟩

/-- The stage, its shifted power, and both scale ratios have logarithmic
subpower bounds. The enclosing stage price also controls the bank count. -/
theorem orbit_calibration_stage_subpower (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n))
    (hw : WindowTests E (newtonWindowCost cost rate) W firstTest)
    (hRate : ∀ᶠ j in atTop, highStageRate old price j ≤ |rate j|)
    (hDominates : ∀ j : ℕ, (j:ℝ) ≤ price j 0) :
    let r (n : ℕ) := (2:ℝ)^(d n)
    let j (n : ℕ) := W.stage (r n)
    subpower atTop (Real.log ∘ L) (fun n => (j n : ℝ)) 0 ∧
      subpower atTop (Real.log ∘ L) (fun n => ((j n : ℝ) + 1)^34) 0 ∧
      subpower atTop (Real.log ∘ L) (fun n => L n / r n) 0 ∧
      subpower atTop (Real.log ∘ L) (fun n => r n / L n) 0 ∧
      subpower atTop (Real.log ∘ L) (fun n => (W.stage (L n ^ 2) : ℝ)) 0 := by
  intro r j
  obtain ⟨hPrice, hSquarePrice⟩ := orbit_calibration_stage_price cal hL hd hw hRate 0
  have hIndex {R : ℕ → ℝ}
      (h : subpower atTop (Real.log ∘ L) (fun n => price (W.stage (R n)) 0) 0) :
      subpower atTop (Real.log ∘ L) (fun n => (W.stage (R n) : ℝ)) 0 := by
    intro ε hε
    filter_upwards [h ε hε] with n hn
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact (hDominates (W.stage (R n))).trans ((le_abs_self _).trans hn)
  have hStage : subpower atTop (Real.log ∘ L) (fun n => (j n : ℝ)) 0 := hIndex hPrice
  have hPower : subpower atTop (Real.log ∘ L) (fun n => ((j n : ℝ) + 1)^34) 0 := by
    intro ε hε
    have hSmall : 0 < ε/68 := div_pos hε (by norm_num)
    have hLog := Real.tendsto_log_atTop.comp hL
    filter_upwards [hStage (ε/68) hSmall, hL.eventually_ge_atTop 1,
      ((tendsto_rpow_atTop hSmall).comp hLog).eventually_ge_atTop (2:ℝ)] with n hj hn hLarge
    let s := Real.log (L n)
    have hs : 0 ≤ s := Real.log_nonneg hn
    have hj₀ : 0 ≤ (j n : ℝ) := Nat.cast_nonneg _
    have hPos : 0 ≤ (j n : ℝ) + 1 := add_nonneg hj₀ zero_le_one
    rw [abs_of_nonneg hj₀, zero_add] at hj
    change (j n : ℝ) ≤ s^(ε/68) at hj
    change (2:ℝ) ≤ s^(ε/68) at hLarge
    rw [abs_of_nonneg (pow_nonneg hPos _), zero_add]
    have hSum : (j n : ℝ) + 1 ≤ s^(ε/68) * s^(ε/68) := calc
      _ ≤ 2 * s^(ε/68) := by linarith only [hj, hLarge]
      _ ≤ _ := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hs _)
    calc
      _ ≤ (s^(ε/68) * s^(ε/68))^34 := pow_le_pow_left₀ hPos hSum _
      _ = s^ε := by
        rw [← Real.rpow_add_of_nonneg hs hSmall.le hSmall.le, ← Real.rpow_mul_natCast hs]
        congr 1
        push_cast
        ring
  have hRatios : ∀ᶠ n in atTop,
      |L n / r n| ≤ ((j n : ℝ) + 1)^34 ∧ |r n / L n| ≤ ((j n : ℝ) + 1)^34 := by
    filter_upwards [hd, hL.eventually_gt_atTop 0] with n hn hl
    obtain ⟨hFirst, _, hRange⟩ := (orbitCalibrationBank.mem cal).mp hn
    have hLate := cal.late (d n) hFirst
    have hj : 0 < (j n : ℝ) := by
      change 0 < (W.stage ((2:ℝ)^(d n)) : ℝ)
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hLate.stage)
    have hr : 0 < r n := by dsimp [r]; positivity
    have hPowerBound : (j n : ℝ)^34 ≤ ((j n : ℝ) + 1)^34 :=
      pow_le_pow_left₀ hj.le (le_add_of_nonneg_right zero_le_one) _
    obtain ⟨hLower, hUpper⟩ := hRange
    change (((j n : ℝ)^34)⁻¹ ≤ L n / r n) at hLower
    rw [← one_div, div_le_div_iff₀ (pow_pos hj 34) hr, one_mul] at hLower
    rw [abs_of_nonneg (div_nonneg hl.le hr.le), abs_of_nonneg (div_nonneg hr.le hl.le)]
    exact ⟨hUpper.trans hPowerBound,
      ((div_le_iff₀ hl).mpr (by simpa only [mul_comm] using hLower)).trans hPowerBound⟩
  refine ⟨hStage, hPower, ?_, ?_, hIndex hSquarePrice⟩
  · intro ε hε
    filter_upwards [hRatios, hPower ε hε] with n hn hBound
    exact hn.1.trans ((le_abs_self _).trans hBound)
  · intro ε hε
    filter_upwards [hRatios, hPower ε hε] with n hn hBound
    exact hn.2.trans ((le_abs_self _).trans hBound)

end QG.Scalar.Dynamics.Einstein
