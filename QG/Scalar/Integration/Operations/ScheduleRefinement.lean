import QG.Scalar.Integration.Operations.Schedule

/-! A later design can use smaller stage indices while retaining the
original bandwidth, costs and overlap tests. The old schedule remains
fixed when choosing the new starts. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration

variable {A : ScheduleInputs}

/-- Add countably many tests at a later scale. The prescribed gap between
old and new indices is enforced by the starts of the original schedule. -/
def StageSchedule.withTests (S : StageSchedule A) (pace : ℕ → ℕ)
    (test : ℕ → ℝ → Prop) (hTest : ∀ n, ∀ᶠ r in atTop, test n r) : ScheduleInputs where
  bandwidth := A.bandwidth
  bandwidthTop := A.bandwidthTop
  bandwidthFloor := A.bandwidthFloor
  startFloor := fun n => max (A.startFloor n) (S.start (pace n))
  test := fun n r => A.test n r ∧ test n r
  overlap := A.overlap
  cost := A.cost
  testEventually := fun n => (A.testEventually n).and (hTest n)
  overlapEventually := A.overlapEventually
  costSubpower := A.costSubpower

namespace StageSchedule

variable (S : StageSchedule A) (pace : ℕ → ℕ)
    {test : ℕ → ℝ → Prop} {hTest : ∀ n, ∀ᶠ r in atTop, test n r}
    (T : StageSchedule (S.withTests pace test hTest))

theorem pace_le_at {r : ℝ} {n : ℕ} (hn : T.start n ≤ r) : pace n ≤ S.index r :=
  le_csSup (S.eligibleBounded r) ((le_max_right _ _).trans ((T.floor n).trans hn))

/-- Each new selected prefix and its successor satisfy every old and
added test, while the old index is at least the prescribed function
of the new index. The earlier bandwidth is identical at every radius. -/
theorem withTests_eventually : ∀ᶠ r in atTop,
    pace (T.index r) ≤ S.index r ∧
      (∀ j ≤ T.index r + 1, A.test j r ∧ A.overlap j r ∧ test j r) := by
  filter_upwards [eventually_ge_atTop (T.start 0)] with r hr
  have hstart := Nat.sSup_mem ⟨0, hr⟩ (T.eligibleBounded r)
  refine ⟨S.pace_le_at pace T hstart, fun j hj => ?_⟩
  obtain ⟨⟨ha, hb⟩, ho⟩ := (T.atIndex hr).2.1 j hj
  exact ⟨ha, ho, hb⟩

/-- Both adjacent stages are tested on the transition radius itself. -/
theorem withTests_atTransition (n : ℕ) :
    let r := T.start (n + 1)
    (pace (n + 1) ≤ S.index r) ∧
    (∀ j ≤ n + 2, A.test j r ∧ A.overlap j r ∧ test j r) := by
  dsimp only
  refine ⟨S.pace_le_at pace T le_rfl, fun j hj => ?_⟩
  obtain ⟨⟨ha, hb⟩, ho⟩ := (T.atTransition n).2.2.1 j hj
  exact ⟨ha, ho, hb⟩

end StageSchedule
end QG.Scalar.Integration
