import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowRate
import QG.Scalar.Fields.Newton.Evolution.HighLiveShell

/-! A common paid window for all live incident dyads. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open Fields (HighLive)
open QG.Scalar.Laboratory (newtonWindowCost newton_window_rate)
open Canonical.CellRegion (scale)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false

/-- The stage height multiplied by the scaled L² cost of its position bump. -/
def broadThinCost (bits : ℕ → ℕ) (ℓ : ℕ → ℝ) (j : ℕ) : ℝ :=
  trialOrderedHeight (bits j) * (ℓ j * Real.sqrt (ℓ j))

/-- At high incident energy, every live dyad reaches both onsets and
pays the thin-interval cost in the same selected windows. -/
theorem broad_thin_schedule {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ}
    {W : Windows} {first : ℕ} {bits : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (windows : WindowTests E (newtonWindowCost cost rate) W first)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    {a : ℝ} (ha : 0 < a) (i₀ j₀ : ℕ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ L : ℝ in atTop, ∀ {e : ℝ} {B : Finset ℕ}, e ≤ a/4 → L^(99/100:ℝ) ≤ L*e →
      HighLive a (L*e) B → ∀ i ∈ B,
      let j := W.stage (scale i)
      i₀ ≤ i ∧ j₀ ≤ j ∧ 1 ≤ L/scale i ∧ 2 * (K * broadThinCost bits ℓ j) ≤ L^(1/20:ℝ) := by
  obtain ⟨pay₀, hPay₀⟩ := eventually_atTop.mp hPay
  have hGrow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 98/100)
  have hStageGrow := W.unbounded.comp hGrow
  have hPrice := (newton_window_rate windows).2 (98/100) 1 (2*K) (1/20)
    (by norm_num) zero_lt_one (by positivity) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hGrow.eventually_ge_atTop (scale i₀),
    hStageGrow.eventually_ge_atTop (max j₀ pay₀),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100)).eventually_ge_atTop (2*a), hPrice]
    with L hL hDyad hStage hGap hRate
  intro e B he hEnergy hLive i hi j
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hd : 0 < L * e := (Real.rpow_pos_of_pos hL₀ _).trans_le hEnergy
  have hSelf : L * e ∈ Icc (31/32 * (L * e)) (33/32 * (L * e)) := by
    constructor <;> linarith only [hd]
  obtain ⟨hLower, hUpper⟩ := (hLive.move hd hSelf).1 i hi
  have hScaleLo : L ^ (98/100 : ℝ) ≤ scale i := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * a by positivity)
    calc
      _ ≤ L ^ (1/100 : ℝ) * L ^ (98/100 : ℝ) :=
        mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hL₀.le _)
      _ = L ^ (99/100 : ℝ) := by rw [← Real.rpow_add hL₀]; norm_num
      _ ≤ L * e := hEnergy
      _ ≤ _ := by linarith only [hLower]
  have hScaleHi : scale i ≤ L := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ ≤ 2 * (L * e) := hUpper
      _ ≤ 2 * (L * (a/4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hL₀.le) (by norm_num)
      _ ≤ a * L := by nlinarith only [mul_nonneg ha.le hL₀.le]
  have hMono : StrictMono scale := pow_right_strictMono₀ (by norm_num)
  have hj : max j₀ pay₀ ≤ j := hStage.trans (W.increasing hScaleLo)
  have hPaid := hPay₀ j ((le_max_right _ _).trans hj)
  have hExp : Real.exp ((2*K) * (1 + |rate j|)) ≤ L ^ (1/20 : ℝ) :=
    hRate (scale i) ⟨hScaleLo, by rwa [Real.rpow_one]⟩
  have hScalePos : 0 < scale i := by unfold scale; positivity
  refine ⟨hMono.le_iff_le.mp (hDyad.trans hScaleLo), (le_max_left _ _).trans hj,
    (one_le_div hScalePos).mpr hScaleHi, ?_⟩
  calc
    2 * (K * broadThinCost bits ℓ j) = (2*K) * broadThinCost bits ℓ j := by ring
    _ ≤ (2*K) * (1 + |rate j|) :=
      mul_le_mul_of_nonneg_left (hPaid.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)
    _ ≤ Real.exp ((2*K) * (1 + |rate j|)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ ≤ _ := hExp

end QG.Scalar.Dynamics.Radiation
