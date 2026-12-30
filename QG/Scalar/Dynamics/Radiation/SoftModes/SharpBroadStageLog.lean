import QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourCutFloors
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledStage

/-! The paid radial threshold bounds the registered stages on broad shells. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Canonical.RadialDelay (Windows)
open private affineLog_subpower from QG.Scalar.Fields.Returns.Gap.RareReturnGapSchedule

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The paid stage threshold bounds the stage by an affine function of
`log (log L)` at radius `L^32`. -/
theorem broad_stage_log (W : Windows) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hPay : ∀ᶠ t in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage t) ≤ t) :
    subpower atTop (fun n => Real.log (L n)) (fun n => (W.stage (L n^32) : ℝ)) 0 := by
  let C : ℝ := 32 / Real.log 2
  let A : ℝ := 3 + Real.log C / Real.log 4
  let B : ℝ := 1 / Real.log 4
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC : 1 ≤ C := by
    dsimp only [C]
    exact (le_div_iff₀ h₂).mpr (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg hC) h₄.le)
  have hB : 0 ≤ B := div_nonneg zero_le_one h₄.le
  have hRadius : Tendsto (fun n => L n^32) atTop atTop :=
    (tendsto_pow_atTop (by decide : (32 : ℕ) ≠ 0)).comp hL
  have hLog : Tendsto (fun n => Real.log (L n)) atTop atTop := Real.tendsto_log_atTop.comp hL
  intro ε hε
  filter_upwards [hRadius.eventually hPay, (W.unbounded.comp hRadius).eventually_ge_atTop 3,
    hLog.eventually_ge_atTop 1, hLog.eventually (affineLog_subpower hA hB ε hε)]
    with n hPrice hStage hOne hSmall
  let j := W.stage (L n^32)
  let k := j - 3
  have hj : (j : ℝ) = (k : ℝ) + 3 := by
    exact_mod_cast (Nat.sub_add_cancel (show 3 ≤ j from hStage)).symm
  have hPow : (2 : ℝ) ^ (4^k : ℕ) ≤ L n^32 := hPrice
  have hFirst := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) _) hPow
  rw [Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hFirst
  have hFourth : (4 : ℝ)^k ≤ C * Real.log (L n) := by
    calc
      _ ≤ (32 * Real.log (L n)) / Real.log 2 := (le_div_iff₀ h₂).mpr hFirst
      _ = _ := by dsimp only [C]; ring
  have hSecond := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 4) k) hFourth
  rw [Real.log_pow, Real.log_mul (ne_of_gt (zero_lt_one.trans_le hC))
    (ne_of_gt (zero_lt_one.trans_le hOne))] at hSecond
  have hBound : (j : ℝ) ≤ A + B * Real.log (Real.log (L n)) := by
    have hk := (le_div_iff₀ h₄).mpr hSecond
    calc
      _ ≤ 3 + (Real.log C + Real.log (Real.log (L n))) / Real.log 4 := by
        linarith only [hj, hk]
      _ = _ := by dsimp only [A, B]; ring
  rw [zero_add, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
  exact hBound.trans ((le_abs_self _).trans (by simpa only [id_eq, zero_add] using hSmall))

variable {N : ℕ} {c : Constants}

/-- Every scheduled shell below `L^32` is dominated by the stage read there. -/
theorem broad_stage_dominate {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (h : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w) {L : ℝ} (i : ℕ)
    (hi : idealColourCutRadius w i ≤ L^32) :
    w.J i ≤ (W.stage (L^32) : ℝ) ∧
      wickVertexDyadicStageLength (w.J i) ≤ 2*(W.stage (L^32) : ℝ) := by
  have hStage : w.J i ≤ (W.stage (L^32) : ℝ) := by
    rw [h.index i, Nat.cast_le]
    exact W.increasing hi
  refine ⟨hStage,?_⟩
  have hj := (w.stage i).1
  have hLog := Real.log_le_sub_one_of_pos (show 0 < w.J i by linarith)
  have hLogNonneg := Real.log_nonneg (show 1 ≤ w.J i by linarith)
  have hLength := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log (w.J i) by linarith)
  unfold wickVertexDyadicStageLength
  linarith only [hStage, hj, hLog, hLength]

end QG.Scalar.Dynamics.Radiation
