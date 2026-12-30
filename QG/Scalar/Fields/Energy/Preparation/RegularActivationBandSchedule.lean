import QG.Scalar.Integration.Operations.ScheduledReferenceActivation

/-! Simultaneous payment of activation prices and earlier regular bandwidth. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.ClockMargins
open QG.Scalar.Integration QG.Scalar.Geometry
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private referenceActivation_fixedCost depth_four_le
  from QG.Scalar.Integration.Operations.ScheduledReferenceActivation

/-- The fixed prices of both reference traces and the other regular data can
be paid by the earlier bandwidth and by the clock budget on one dyadic
selection. The earlier bandwidth is carried from the given schedule. -/
theorem exists_paidRegularActivationSchedule {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (base : Schedule) (A : ScheduleInputs) (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n) :
    ∃ (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (S : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, S.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      let s := S.installedDyadicClockSchedule base (S.dyadicDepth_spacing p hStart hGap).1
      ∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j
          (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
        W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) := by
  choose B hB hCost using referenceActivation_fixedCost a base
  choose N hN using fun n => eventually_atTop.mp
    ((base.slow base.band (by simp)).1.eventually_ge_atTop (max (B n) (W n)))
  let C := (A.withFixedCost W hW).withFixedCost B hB
  let C' : ScheduleInputs := { C with startFloor := fun n => max (C.startFloor n) (r (N n)) }
  obtain ⟨S', p, hs', hGap⟩ := existsDyadicStageSchedule C'
  let S : StageSchedule C :=
    { start := S'.start
      first := S'.first
      spacing := S'.spacing
      floor := fun n => (le_max_left _ _).trans (S'.floor n)
      valid := S'.valid }
  have hStart (n : ℕ) : S.start n = r (p n) := hs' n
  let steps := S.dyadicDepth_spacing p hStart hGap
  let s := S.installedDyadicClockSchedule base steps.1
  have hBase : s.band = base.band := rfl
  have hDepth : s.m = S.dyadicDepth := rfl
  refine ⟨B, hB, S, p, hStart, hGap, ?_⟩
  filter_upwards [StageSchedule.dyadicDepth_eventually S,
    radialDyad_tendsto.eventually S.indexEventually,
    radialDyad_tendsto.eventually_ge_atTop (S.start 0)] with j hj hs hFirst
  have hIndex : s.m j = S.index (r j) := by rw [hDepth, hj]
  have hLe : S.start (s.m j) ≤ r j := by
    rw [hIndex]
    exact Nat.sSup_mem ⟨0, hFirst⟩ (S.eligibleBounded _)
  have hNle : N (s.m j) ≤ j := radialDyad_strictMono.le_iff_le.mp
    ((le_max_right _ _).trans ((S'.floor (s.m j)).trans hLe))
  have hBand : max (B (s.m j)) (W (s.m j)) ≤ s.band j := by
    rw [hBase]
    exact hN _ _ hNle
  have hBand₂ : s.band j ≤ 2 * s.band j := by
    linarith [(s.slow s.band (by simp)).2.2 j]
  have hPaid : |C.cost (s.m j) (r j)| ≤ r j ^ ScheduleInputs.exponent (s.m j) := by
    rw [hIndex]
    exact hs.2.2.2.1 _ (Nat.le_succ _)
  have hBpaid : B (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    le_min ((le_max_right _ _).trans ((le_abs_self _).trans hPaid))
      ((le_max_left _ _).trans (hBand.trans hBand₂))
  have hWpaid : W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j) :=
    le_min ((le_max_right _ _).trans
      ((le_abs_self _).trans ((le_max_left _ _).trans ((le_abs_self _).trans hPaid))))
      ((le_max_right _ _).trans (hBand.trans hBand₂))
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  refine ⟨fun i t ht => ?_, hWpaid⟩
  obtain ⟨hd, hx⟩ := hCost (s.m j) i t
    ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left hHeight (by norm_num))⟩
  exact ⟨fun k hk x l hl => (hd k hk x l hl).trans hBpaid, hx.trans hBpaid⟩

end QG.Scalar.Fields
