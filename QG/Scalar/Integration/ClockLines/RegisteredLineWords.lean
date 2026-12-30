import QG.Scalar.Integration.ClockLines.RegisteredLineCompression
import QG.Scalar.Integration.Experiments.RegisteredPaidProfiles

/-! Choose the occupied compression, the localized table and the
Newton word on the same clock. The energy and occupation windows
precede the lower bound on the guard base. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson Fields Scattering QG.Scalar.Laboratory
open Scattering.ParticleCalibration
open RegisteredClockBlocks RegisteredNearby RegisteredContinuation
open RegisteredSplitting RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The same early and late starts work for all subsequent guard
bases, trajectories, placement maps and upper calibration lists.
The angle, the signed rate and both meeting prices use these starts. -/
theorem exists_lineWords (c : Constants) {n : ℕ} (cube : WickVertexCubeFamily n) :
    ∃ shell : ℕ → Op completedHilbert,
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ᶠ visible : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
      {j₀ : ℕ} {η δ : ℝ} {Z : Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      {motion : Bool → NewtonLocalGroup c},
      A.adjust = 0 → FittedFieldAction S.fit → 0 ≤ η → NewtonLocalRotation Z motion →
      TrialOnsets S.design.windows →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ {E : ScheduleInputs} {price cost rate : ℕ → ℝ},
      WindowTests E (einsteinEnergyStageCost c price cost) S.design.windows S.blocks.trialPower →
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      WindowTests E (newtonWickCost c S.blocks.a (fun j => b j) widths)
        S.design.windows S.blocks.trialPower →
    ∀ {τ : ℝ}, τ ∈ Ioc (0 : ℝ) (1/2048) →
    ∀ sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ,
    ∃ K ≥ (17 : ℝ), ∃ Khead ≥ (1 : ℝ),
    ∀ (pair : Canonical.BH.Pair (Barriers.threshold c (D.e.bound * D.e.small)))
      (inputs : ScheduleInputs) (extra : StageSchedule inputs → ScheduleInputs)
      (menu : ℕ → Finset Wave) (prompt : ℕ),
    ∃ clock : RegisteredClockStarts pair inputs
        (fun t => ((extra t).afterWindows S.design.windows S.blocks.trialPower).withPrompt menu),
    ∀ᶠ N : ℕ in atTop, prompt ≤ N ∧ QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
      clock.MeetingPrices c E price (newtonWindowCost cost rate)
        (newtonWickCost c S.blocks.a (fun j => b j) widths) N ∧
      BeforeFrames D collision S trial Y N ∧
    ∃ (L : LineLaunch clock N) (U : LineEnergy L c) (Zf : LineFraction U.E),
      (∀ a : ℝ, ∃ G : LineCompression U Zf, a ≤ G.d.guard.base) ∧
    ∃ T : QG.Scalar.Binding.PrivateBinding.Table sched N, TableBounds T K Khead ∧
      ClockWords S Y motion shell clock N := by
  obtain ⟨shell, kernel, rays⟩ := physical_rays c cube
  refine ⟨shell, kernel, ?_⟩
  filter_upwards [rays] with visible positions
  intro r₀ cap horizon D A ρ collision S b widths C trial j₀ η δ Z Y motion hAdj action hη
    rotation onsets high E price cost rate paid rates wick τ hτ sched
  have both : WindowTests E (einsteinEnergyStageCost c price (newtonWindowCost cost rate))
      S.design.windows S.blocks.trialPower := by
    intro u hu
    obtain ⟨h, rest⟩ := paid u hu
    exact ⟨max_le (rates u hu).1 ((le_max_right _ _).trans h), rest⟩
  obtain ⟨K, hK, Khead, hKhead, tables⟩ := eventually_tables c hτ sched
  refine ⟨K, hK, Khead, hKhead, ?_⟩
  intro pair inputs extra menu prompt
  obtain ⟨clock, compression⟩ := exists_lineCompression c pair (Barriers.threshold_pos c _) inputs
    (fun t => ((extra t).afterWindows S.design.windows S.blocks.trialPower).withPrompt menu)
  refine ⟨clock, ?_⟩
  filter_upwards [eventually_ge_atTop prompt, compression, clock.eventually_meetingPrices c both wick,
    eventually_before_frames D collision S trial Y hAdj action hη, tables]
    with N hp hN meet ready table
  obtain ⟨live, L, U, Zf, guard⟩ := hN
  obtain ⟨T, bounds⟩ := table
  refine ⟨hp, live, meet, ready, L, U, Zf, guard, T, bounds, ?_⟩
  unfold ClockWords
  filter_upwards [eventually_ge_atTop N, positions S Y rotation (clock.schedule N) onsets high,
    eventually_ultrasoft S] with first floor install soft
  obtain ⟨starts, _, w, hw, dist⟩ := install
  refine ⟨floor, starts, w, hw, ?_⟩
  intro modes compact dim tolerance positive
  obtain ⟨space, species, floors, use⟩ := dist modes compact dim tolerance positive
  refine ⟨space, species, floors, ?_⟩
  intro P P' hP hP'
  obtain ⟨captures, ⟨word⟩⟩ := use P P' hP hP'
  exact ⟨captures, word, soft word, word.common_windows clock floor⟩

end QG.Scalar.Integration.Marked
