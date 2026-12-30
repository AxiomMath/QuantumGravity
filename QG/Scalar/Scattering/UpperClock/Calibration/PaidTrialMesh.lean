import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageSchedule
import QG.Scalar.Scattering.UpperClock.Operators.UpperReserveBlocks

/-! The paid stage schedule and its actual onsets on one reserve mesh. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Scattering

open Canonical Canonical.RadialDelay

structure TrialOnsets (W : Windows) : Prop where
  step : ∀ r, W.stage (2*r) ≤ W.stage r + 1
  levels : ∃ d : ℕ → ℕ, (∀ n, 4 ≤ (2 : ℝ)^d n) ∧
    (∀ n, ((2 : ℝ)^d n)^(n+5) ≤ (2 : ℝ)^d (n+1)) ∧
    ∀ n t, t ∈ Ico ((2 : ℝ)^d n) ((2 : ℝ)^d (n+1)) → W.stage t = n+3

/-- Choose one window schedule and retain its onsets when placing the fine mesh
and reserve blocks. Each active radius pays the price of its actual stage. -/
theorem exists_paidTrialMesh (J : ℕ) (hJ : 3 ≤ J) (cost : {j : ℕ // J ≤ j} → ℝ)
    {a B εM high δ : ℝ} (ha : a ∈ Ioc 0 4) (hB : 0 < B) (hM : 0 < εM)
    (hhigh : 0 < high) (hδ : δ ∈ Ioo 0 1) (fastStart : ℕ) (floor : ℝ) :
    ∃ (W : Windows) (M : RadialDelay.UpperMesh) (C : CellReserve.Blocks M),
      W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
      (∀ r, 3 ≤ W.stage r) ∧ TrialOnsets W ∧ M.B = B ∧ M.ε = εM ∧ C.a = a ∧
      1 ≤ C.Eres ∧ floor < C.Eres ∧
      (∀ r ≥ C.Eres, (W.stage r : ℝ) ≤ 1 + Real.log (1+r)) ∧
      ∀ r ≥ CellRegion.scale C.trialPower, ∃ hj : J ≤ W.stage r, cost ⟨W.stage r,hj⟩ ≤ r := by
  let stageCost (j : ℕ) := if hj : J ≤ j then cost ⟨j, hj⟩ else 1
  obtain ⟨W, d, hHigh, hRatio, hFast, hMin, hCost, hStep, hFour, hSep, hLevels⟩ :=
    exists_trialWindows_of_stageThreshold stageCost hhigh hδ fastStart
  have hLateStage : ∀ᶠ r in atTop, J ≤ W.stage r := by
    simpa only [Nat.sub_add_cancel hJ] using tendsto_atTop.mp W.unbounded (J - 3 + 3)
  obtain ⟨stageFrom, hStage⟩ := eventually_atTop.mp hLateStage
  obtain ⟨slowFrom, hSlow⟩ := eventually_atTop.mp W.slow
  have hPow : Tendsto (fun m : ℕ => (2 : ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hReserve : Tendsto (fun m => CellReserve.reserveStart a m) atTop atTop := by
    simpa only [CellReserve.reserveStart, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hPow.const_mul_atTop (div_pos ha.1 (by norm_num : (0 : ℝ) < 4))
  have hTrial : ∀ᶠ m in atTop, max stageFrom ((2 : ℝ)^d 0) ≤ CellRegion.scale m :=
    hPow.eventually (eventually_ge_atTop _)
  have hLarge : ∀ᶠ m in atTop, max (max B floor) (max 1 slowFrom) < CellReserve.reserveStart a m :=
    hReserve.eventually (eventually_gt_atTop _)
  obtain ⟨m, hmTrial, hmReserve⟩ := (hTrial.and hLarge).exists
  have hmFloor : max B floor < CellReserve.reserveStart a m :=
    (le_max_left _ _).trans_lt hmReserve
  have hmSlow : max 1 slowFrom < CellReserve.reserveStart a m :=
    (le_max_right _ _).trans_lt hmReserve
  have hmOne : 1 ≤ CellReserve.reserveStart a m := (le_max_left _ _).trans hmSlow.le
  obtain ⟨M, C, hMB, hMε, hCa, hCm⟩ :=
    CellReserve.exists_upperReserveBlocks B a εM m hB ha hM
      ((le_max_left _ _).trans_lt hmFloor) hmOne
  have hEres : C.Eres = CellReserve.reserveStart a m := by rw [CellReserve.Blocks.Eres, hCa, hCm]
  refine ⟨W, M, C, hHigh, hRatio, hFast, hMin, ⟨hStep, d, hFour, hSep, hLevels⟩, hMB, hMε, hCa,
    hEres.symm ▸ hmOne, hEres.symm ▸ (le_max_right _ _).trans_lt hmFloor, ?_, ?_⟩
  · intro r hr
    rw [hEres] at hr
    exact hSlow r ((le_max_right _ _).trans (hmSlow.le.trans hr))
  · intro r hr
    rw [hCm] at hr
    have hStart := hmTrial.trans hr
    have hj := hStage r ((le_max_left _ _).trans hStart)
    refine ⟨hj, ?_⟩
    simpa only [stageCost, dite_eq_left hj] using hCost r ((le_max_right _ _).trans hStart)

end QG.Scalar.Scattering
