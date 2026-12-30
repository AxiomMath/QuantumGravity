import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCost
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationList
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationStage
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCount
import QG.Scalar.Fields.Newton.Readings.HighScalar

/-! One stage test pays for both sides of the ordered product and
all raw graph orders. It is selected before the windows and the dates. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open scoped Classical ContDiff
set_option maxRecDepth 8192
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {W : Windows} {start D : ℝ} {first i : ℕ} {F : Table c}
    {L s : ℕ → ℝ} {d : ℕ → ℕ} {I : Set ℝ} {y : ℕ → ℝ → Amp}
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ}

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Core" => movingEnergyCore Jc
local notation "EndJ" => Module.End ℂ Core

def orbitCalibrationPrice (F : Table c) (j p : ℕ) : ℝ :=
  max (max (j:ℝ) ((j:ℝ)^128))
    (max (orbitCalibrationReadPrice c j p)
      (highRawPrice c (orbitCalibrationRawPrice F j) (orbitCalibrationRawPrice.one F j) p))

theorem orbitCalibrationPrice.stage (F : Table c) (j : ℕ) : (j:ℝ) ≤ orbitCalibrationPrice F j 0 := by
  unfold orbitCalibrationPrice
  exact (le_max_left _ _).trans (le_max_left _ _)

/-- Prices on one cofinal row. The exterior factor is precisely the
change from the dyadic square to the common square. -/
structure OrbitCalibrationPaid (F : Table c) (W : Windows) (L : ℕ → ℝ) (d : ℕ → ℕ) : Prop where
  top : Tendsto (fun n => W.stage ((2:ℝ)^(d n))) atTop atTop
  raw : ∀ p, subpower atTop (Real.log ∘ L) (fun n =>
    let j := W.stage ((2:ℝ)^(d n))
    highRawPrice c (orbitCalibrationRawPrice F j) (orbitCalibrationRawPrice.one F j) p) 0
  read : ∀ p, subpower atTop (Real.log ∘ L)
    (fun n => orbitCalibrationReadPrice c (W.stage ((2:ℝ)^(d n))) p) 0
  gate : subpower atTop L (fun n => (W.stage ((2:ℝ)^(d n)):ℝ)^128) 0
  factor : subpower atTop (Real.log ∘ L) (fun n => ((2:ℝ)^(d n)/L n)^2) 0

theorem orbit_calibration_paid (cal : Calibration c W start D first F)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hd : ∀ᶠ n in atTop, d n ∈ orbitCalibrationBank W first i (L n)) :
    OrbitCalibrationPaid F W L d := by
  have hPay (p) := (orbit_calibration_stage_price cal hL hd hw hRate p).1
  obtain ⟨_,_,_,hRatio,_⟩ := orbit_calibration_stage_subpower cal hL hd hw hRate
    (orbitCalibrationPrice.stage F)
  refine ⟨(orbit_calibration_stage_top cal hL hd).2,?_,?_,?_,?_⟩
  · intro p
    refine high_subpower_mono (hPay p) (.of_forall fun n => ?_)
    let j := W.stage ((2:ℝ)^(d n))
    have hPrice := (high_raw_price c (orbitCalibrationRawPrice F j)
      (orbitCalibrationRawPrice.one F j) p).choose_spec.1
    change |highRawPrice c (orbitCalibrationRawPrice F j) (orbitCalibrationRawPrice.one F j) p| ≤
      orbitCalibrationPrice F j p
    unfold orbitCalibrationPrice highRawPrice
    rw [abs_of_nonneg (zero_le_one.trans ((orbitCalibrationRawPrice.one F j p).trans hPrice))]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · intro p
    refine high_subpower_mono (hPay p) (.of_forall fun n => ?_)
    let j := W.stage ((2:ℝ)^(d n))
    have hRead : 0 ≤ orbitCalibrationReadPrice c j p := by
      have h := (high_read_cost c p (orbit_calibration_smooth j) (K := (j:ℝ)^34)
        (Hf := (j:ℝ)) (r₀ := (j:ℝ)^34) (B := (j:ℝ)^128) (by positivity) (by positivity)
        (by positivity) (by positivity)).choose_spec.1
      unfold orbitCalibrationReadPrice
      exact add_nonneg (add_nonneg (zero_le_one.trans h) (by positivity)) zero_le_one
    rw [abs_of_nonneg hRead]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · refine high_subpower_log hL (high_subpower_mono (hPay 0) (.of_forall fun n => ?_))
    unfold orbitCalibrationPrice
    rw [abs_of_nonneg (by positivity)]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · simpa only [pow_two] using
      closing_pair_subpower_mul (Real.tendsto_log_atTop.comp hL) hRatio hRatio

theorem orbit_calibration_bank_price (cal : Calibration c W start D first F)
    (hw : WindowTests E (newtonWindowCost cost rate) W power)
    (hRate : ∀ᶠ j in atTop, highStageRate old (orbitCalibrationPrice F) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop) (i : ℕ) :
    subpower atTop (Real.log ∘ L) (fun n => ((orbitCalibrationBank W first i (L n)).card:ℝ)) 0 := by
  have hSquare : Tendsto (fun n => L n ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hL
  have hUpper : ∀ᶠ n in atTop, L n^2 ≤ (L n)^(32:ℝ) := by
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  refine orbit_calibration_count cal i hL (high_subpower_mono
    (high_stage_price hw hRate hL hSquare hUpper 0) (.of_forall fun n => ?_))
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact orbitCalibrationPrice.stage F _

end QG.Scalar.Dynamics.Einstein
