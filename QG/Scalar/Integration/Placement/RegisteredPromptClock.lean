import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.Integration.Placement.RegisteredFixedExclusion
import QG.Scalar.BlackHoles.Records.Release.ReleasedPromptOpening

/-! The finite prompt menu, travel margins and fixed-row exclusion on
the same starts and floor as the paired radial installation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson
open Canonical.OldPrompt Canonical.ReleasedColumn
open QG.Scalar.Records
open QG.Scalar.Evaporation.ClockJoinStoppedPromptOpening (openingExteriorNorm)
open private StageSchedule.dyadicDepth_eventually from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} {menu : ℕ → Finset Wave}
    {c : Constants} {barrier : Barrier} {N : ℕ}

def ScheduleInputs.withPrompt (A : ScheduleInputs) (menu : ℕ → Finset Wave) : ScheduleInputs :=
  { A with
    test := fun n u => A.test n u ∧ releasePromptTest menu n u
    testEventually := fun n => (A.testEventually n).and (releasePromptTest_eventually menu n) }

def StageSchedule.beforePrompt (S : StageSchedule (A.withPrompt menu)) : StageSchedule A where
  start := S.start
  first := S.first
  spacing := S.spacing
  floor := S.floor
  valid n u h := by
    have hv := S.valid n u h
    exact ⟨hv.1, fun k hk => ⟨(hv.2.1 k hk).1.1, (hv.2.1 k hk).2⟩, hv.2.2⟩

/-- The aperture design and the finite pulse lists precede the clock.
The reserve is on the elementary carrier. Neither the fits nor the
operating tables are arguments to the resulting common floor. -/
theorem exists_registeredPromptClock (c : Constants) (a : Canonical.BH.Pair J)
    (A : ScheduleInputs) (extra : StageSchedule A → ScheduleInputs)
    (menu : ℕ → Finset Wave) (E : Canonical.Aperture.Family barrier)
    {C τ : ℝ} (hC : 0 < C) (hτ : τ ≤ 1/2048) :
    ∃ D : RegisteredClockStarts a A (fun S => (extra S).withPrompt menu),
      ∀ᶠ N in atTop, QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
        releasePromptFloor E ≤ N ∧ RegisteredFixedExclusion c N ∧
        Nonempty (RegisteredFractionInstallation a (D.schedule N)) ∧
        Nonempty (QG.Scalar.Binding.BindingReserveInputs.Data (elementaryInputs c).witness
          QG.Scalar.Binding.radiusCalibration N C τ) := by
  obtain ⟨D, hD⟩ := exists_registeredCommonClock a A (fun S => (extra S).withPrompt menu)
  refine ⟨D, ?_⟩
  filter_upwards [hD, eventually_ge_atTop (releasePromptFloor E),
    eventually_registeredFixedExclusion c,
    QG.Scalar.Binding.PhysicalBindingFactor.exists_rows c hC hτ] with N hn he hf hb
  exact ⟨hn.1, he, hf, hn.2, hb⟩

namespace RegisteredClockStarts

variable (D : RegisteredClockStarts a A (fun S => (extra S).withPrompt menu))
    {x : Realized c} {f : Factors x} {w : Field x}
    {Y : Canonical.BH.System w f J barrier} (hs : Y.clock.s = D.schedule N)
    (hf : releasePromptFloor Y.designs ≤ N)

include hs hf in
theorem promptFloor : releasePromptFloor Y.designs ≤ Y.clock.s.floor := by
  rw [hs, (D.timing N).1]
  exact hf

/-- One shutter on every valid label supplies both the lossless
two-output flight and the square law on every input. -/
theorem promptOptics :
    let optics := releasePromptOptics (B := Y) (D.promptFloor hs hf)
    InstalledWindowEquations (B := Y) optics ∧
      ∀ l hl, Canonical.Aperture.lossless (optics l hl) ∧ ∀ u, opticalSquare (optics l hl) u :=
  ⟨releasePromptOptics_windows _, fun _ hl => releasePromptOptics_lossless _ hl⟩

include hs hf in
/-- The menu index here is the installed clock depth. The estimate
holds at matched openings, for all pulse readouts and both neighbours. -/
theorem promptExterior (I : Canonical.BH.Inputs Y)
    (hw : InstalledWindowEquations (B := Y) I.released.optical)
    (hpick : ∀ᶠ j in atTop, ∀ u z, ∃ m ≤ Y.clock.s.m j + 1, I.profile.pick j u z ∈ menu m)
    (p : ℝ) (hp : 0 < p) :
    ∀ᶠ R in atTop, ∀ hR : 0 < R, ∀ q : ScalarModel.BH.Front.Fine, active R q.1.1 →
      ∀ hl : Canonical.BH.valid Y.clock.s q.1, ∀ s : IdleLaw.Setting,
      ∀ hAge : joinAge R q.1 = opens s, ∀ hKey : key q.1 = s,
      openingExteriorNorm I hR hl s hAge hKey ^ 2 ≤ R ^ (-p) := by
  apply release_openingExterior_uniform I (D.promptFloor hs hf) hw D.physical menu
    (fun _ _ h => h.2) _ p hp
  filter_upwards [hpick, StageSchedule.dyadicDepth_eventually D.clock] with j hj hDepth
  rw [hs, (D.timing N).2.2.1, hDepth] at hj
  exact hj

end RegisteredClockStarts

end QG.Scalar.Integration
