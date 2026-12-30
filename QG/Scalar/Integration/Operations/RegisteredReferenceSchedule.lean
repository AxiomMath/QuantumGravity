import QG.Scalar.Integration.Operations.EarlierRegularBandwidth
import QG.Scalar.Integration.Operations.ScheduleRefinement

/-! Common starts for the signed launch, enlarged reference dates and
the regular bandwidth fixed before the clock. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH
open Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection
open private has_neighbouring from QG.Scalar.Integration.Operations.ClockNeighbourGrowth
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation

variable {A : ScheduleInputs} {J : ℝ} (a : Canonical.BH.Pair J)

/-- Include every fixed Fourier order through the chosen
depth, on both continuations and the whole enlarged date interval. -/
def registeredReferenceTest (n : ℕ) (R : ℝ) : Prop :=
  ∀ k ≤ n, ∀ (i : Bool) t, t ∈ Icc 0 (200 * max 100 (n + 1 : ℝ)) →
      (∀ l ≤ 2, decay (referencePath a i t) l (R ^ ScheduleInputs.exponent n)) ∧
      xNorm k (referencePath a i t) ≤ R ^ ScheduleInputs.exponent n

theorem registeredReferenceTest_eventually (n : ℕ) :
    ∀ᶠ R in atTop, registeredReferenceTest a n R := by
  let s := registeredBaseClock 0 registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  have hHeight : max 100 (n + 1 : ℝ) ≤ s.h (n + 4) := by
    change _ ≤ 100 + ((n + 4 : ℕ) : ℝ)
    push_cast
    exact max_le (by linarith) (by linarith)
  unfold registeredReferenceTest
  simp only [← Finset.mem_Iic]
  apply (eventually_all_finset _).mpr
  intro k _
  obtain ⟨B, _, hB⟩ := exists_referenceActivationCost a s k n
  filter_upwards [(tendsto_rpow_atTop (ScheduleInputs.exponent_pos n)).eventually_ge_atTop B]
    with R hPay i t ht
  obtain ⟨hd, hx⟩ := hB i t ⟨ht.1, ht.2.trans
    (mul_le_mul_of_nonneg_left hHeight (by norm_num))⟩
  exact ⟨fun l hl z b hb => (hd l (Finset.mem_Iic.mp hl) z b hb).trans hPay, hx.trans hPay⟩

/-- The earlier index dominates the powers needed to pay any fixed
power of its bandwidth within the later clock cap. -/
def registeredReferenceInputs (S : StageSchedule A) : ScheduleInputs :=
  S.withTests (fun n => (n + 16)^3) (registeredReferenceTest a)
    (registeredReferenceTest_eventually a)

/-- Recover all original stage obligations with exactly the starts
chosen after paying the additional price. -/
def StageSchedule.beforeFixedCost {B : ℕ → ℝ} {hB : ∀ n, 0 ≤ B n}
    (C : StageSchedule (A.withFixedCost B hB)) : StageSchedule A where
  start := C.start
  first := C.first
  spacing := C.spacing
  floor := C.floor
  valid n R h := by
    obtain ⟨hR, ht, hb, hc, hi⟩ := C.valid n R h
    refine ⟨hR, ht, hb, fun k hk => ?_, hi⟩
    exact (le_max_left |A.cost k R| (B k)).trans ((le_abs_self _).trans (hc k hk))

/-- Even a four-dyad enlargement at an active radius can only reach
the first successor. This includes either end of a transition. -/
theorem StageSchedule.active_depth_le_succ (C : StageSchedule A)
    (p : ℕ → ℕ) (hStart : ∀ n, C.start n = r (p n))
    (hGap : ∀ n, p n + 12 ≤ p (n + 1)) {R : ℝ} {j : ℕ} (hj : active R j) :
    C.dyadicDepth (j + 4) ≤ C.index R + 1 := by
  let n := C.index R + 1
  have hNext : R < C.start n := by
    by_contra! h
    have hn : n ≤ C.index R := le_csSup (C.eligibleBounded R) h
    exact Nat.not_succ_le_self _ hn
  have hSpace : 4096 * C.start n ≤ C.start (n + 1) := by
    rw [hStart, hStart, show (4096 : ℝ) * r (p n) = r (p n + 12) by
      rw [r, r, pow_add]; ring]
    exact radialDyad_strictMono.monotone (hGap n)
  have hEnd : r (j + 4) < C.start (n + 1) := by
    have hj' : r (j + 4) = r j * 16 := by norm_num [r, pow_add]
    have hr : 0 < r j := by unfold r; positivity
    linarith only [hj', hj.2, hr, hNext, hSpace]
  have hMono : Monotone C.start :=
    monotone_nat_of_le_succ fun i => (le_add_of_nonneg_right zero_le_one).trans (C.spacing i)
  apply max_le (Nat.succ_le_succ (Nat.zero_le _))
  apply csSup_le'
  intro k hk
  by_contra! h
  exact (not_le_of_gt hEnd) ((hMono h).trans hk)

variable (S : StageSchedule A) (C : StageSchedule (registeredReferenceInputs a S))
  (p : ℕ → ℕ) (hStart : ∀ n, C.start n = r (p n))
  (hGap : ∀ n, p n + 12 ≤ p (n + 1)) (s : Schedule)

include hStart hGap in
/-- The two actual reference profiles have the prescribed price on the
selected and neighbouring launch dates at every fixed Fourier order. -/
theorem StageSchedule.registeredReferencePrice (hh : s.h = C.clockHeight)
    (hm : s.m = C.dyadicDepth) (k : ℕ) :
    ∀ᶠ j in atTop, ReferenceActivationCost a s k j
      (r j ^ ScheduleInputs.exponent (s.m j)) := by
  have hStep := C.dyadicDepth_spacing p hStart hGap
  filter_upwards [StageSchedule.dyadicDepth_eventually C,
    radialDyad_tendsto.eventually C.indexEventually,
    (C.indexTop.comp radialDyad_tendsto).eventually_ge_atTop k] with j hj hC hk
  have hHeight : s.h (j + 4) ≤ max 100 (C.index (r j) + 1 : ℝ) := by
    rw [hh, StageSchedule.clockHeight, ← hj]
    apply max_le_max le_rfl
    exact_mod_cast depth_four_le hStep.1 hStep.2 j
  have hTest : registeredReferenceTest a (C.index (r j)) (r j) :=
    (hC.2.1 _ (Nat.le_succ _)).1.2
  intro i t ht
  rw [hm, hj]
  exact hTest k hk i t ⟨ht.1, ht.2.trans
    (mul_le_mul_of_nonneg_left hHeight (by norm_num))⟩

include hStart hGap in
/-- The joint price also holds at every real radius on the full
activation interval, including the change of stage. -/
theorem StageSchedule.registeredActivationPrice (hh : s.h = C.clockHeight) (q : ℕ) :
    ∀ᶠ R in atTop, ∀ (i : Bool) t, t ∈ Icc 0 (2 * activation s R / R) →
      (∀ l ≤ 2, decay (referencePath a i t) l (R ^ ScheduleInputs.exponent (C.index R))) ∧
      xNorm q (referencePath a i t) ≤ R ^ ScheduleInputs.exponent (C.index R) := by
  filter_upwards [C.indexEventually, C.indexTop.eventually_ge_atTop q] with R hC hq i t ht
  obtain ⟨_, j, hj, _⟩ := has_neighbouring 1 hC.1
  have hHeight : s.h (j + 4) ≤ max 100 (C.index R + 1 : ℝ) := by
    rw [hh, StageSchedule.clockHeight]
    apply max_le_max le_rfl
    exact_mod_cast C.active_depth_le_succ p hStart hGap hj
  have hTest : registeredReferenceTest a (C.index R) R :=
    (hC.2.1 _ (Nat.le_succ _)).1.2
  exact hTest q hq i t ⟨ht.1, ht.2.trans ((activation_relative_le_fourth s hj).trans
    (mul_le_mul_of_nonneg_left hHeight (by norm_num)))⟩

end QG.Scalar.Integration
