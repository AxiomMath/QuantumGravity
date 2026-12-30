import QG.Scalar.Integration.Propagation.RegisteredWindowSelection
import QG.Scalar.Integration.Placement.RegisteredPromptClock

/-! The high clock at one active dyad can use the radial prices at
every other active dyad. Both transitions and the true prompt menu
are tested on these same starts. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical.RadialDelay (Windows)
open RegisteredContinuation (WindowTests)
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

def ScheduleInputs.afterWindows (A : ScheduleInputs) (W : Windows) (first : ℕ) :
    ScheduleInputs :=
  { A with
    test := fun n R =>
      A.test n R ∧ (2:ℝ)^first ≤ R / 16 ∧ n + 1 ≤ W.stage (R / 16)
    testEventually := by
      have ht : Tendsto (fun R : ℝ => R / 16) atTop atTop :=
        tendsto_id.atTop_div_const (by norm_num)
      intro n
      exact (A.testEventually n).and ((ht.eventually_ge_atTop _).and
        ((W.unbounded.comp ht).eventually_ge_atTop _)) }

namespace RegisteredClockStarts

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} {menu : ℕ → Finset Wave}
    {W : Windows} {first : ℕ} {E : ScheduleInputs} {cost : ℕ → ℝ}
    (D : RegisteredClockStarts a A
      (fun S => ((extra S).afterWindows W first).withPrompt menu))

theorem window_neighbours (N : ℕ) (tests : WindowTests E cost W first) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ k, active R k →
      let m := (D.schedule N).m j
      let n := W.stage (r k)
      (2:ℝ)^first ≤ r k ∧ m + 1 ≤ n ∧ cost n ≤ r k ∧
      E.stage n (r j) ∧ E.stage (n+1) (r j) ∧
      (extra D.early).test m (r j) ∧ (extra D.early).overlap m (r j) ∧
      Records.releasePromptTest menu m (r j) := by
  have h : ∀ᶠ j : ℕ in atTop,
      let m := (D.schedule N).m j
      ((extra D.early).afterWindows W first).test m (r j) ∧
      (extra D.early).overlap m (r j) ∧ Records.releasePromptTest menu m (r j) := by
    filter_upwards [StageSchedule.dyadicDepth_eventually D.clock,
      radialDyad_tendsto.eventually D.physical.indexEventually] with j hj hp
    rw [(D.timing N).2.2.1, hj]
    have hm := hp.2.1 _ (Nat.le_succ _)
    exact ⟨hm.1.1, hm.2, hm.1.2⟩
  filter_upwards [Geometry.eventually_active_stage_of_eventually
    (h.mono fun _ hj _ _ => hj)] with R hR j hj k hk m n
  obtain ⟨⟨ht, h₀, hn⟩, ho, hp⟩ := hR j hj
  have h₁ : r j / 16 ≤ r k := by linarith only [hj.2, hk.1]
  have h₂ : r k ≤ 16 * r j := by linarith only [hk.2, hj.1]
  have hstart := h₀.trans h₁
  obtain ⟨hc, hm⟩ := tests (r k) hstart
  obtain ⟨ha, hb, _⟩ := hm (r j) h₂
  exact ⟨hstart, hn.trans (W.increasing h₁), hc, ha, hb, ht, ho, hp⟩

end RegisteredClockStarts
end QG.Scalar.Integration
