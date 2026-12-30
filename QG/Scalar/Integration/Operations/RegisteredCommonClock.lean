import QG.Scalar.Integration.Calibration.RegisteredFractionSelection
import QG.Scalar.Integration.Operations.RegisteredClockBandwidth

/-! A single set of late starts for the physical tests, the Fourier
prices, both signed continuations and the installed radial stages. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Canonical.ClockMargins
open QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
  {extra : StageSchedule A → ScheduleInputs}

/-- Adding a full stage, including its transition tests, permits the
second bandwidth and prices to depend on the earlier schedule. -/
def ScheduleInputs.addStages (A B : ScheduleInputs) : ScheduleInputs :=
  { A with
    startFloor := fun n => max (A.startFloor n) (B.startFloor n)
    test := fun n R => A.test n R ∧ B.stage n R
    testEventually := fun n => (A.testEventually n).and (B.stageEventually n) }

def StageSchedule.leftStages {B : ScheduleInputs} (C : StageSchedule (A.addStages B)) :
    StageSchedule A where
  start := C.start
  first := C.first
  spacing := C.spacing
  floor n := (le_max_left _ _).trans (C.floor n)
  valid n R h := by
    have hv := C.valid n R h
    exact ⟨hv.1, fun k hk => ⟨(hv.2.1 k hk).1.1, (hv.2.1 k hk).2⟩, hv.2.2⟩

def StageSchedule.rightStages {B : ScheduleInputs} (C : StageSchedule (A.addStages B)) :
    StageSchedule B where
  start := C.start
  first := C.first
  spacing := C.spacing
  floor n := (le_max_right _ _).trans (C.floor n)
  valid n R h := ((C.valid n R h).2.1 n (Nat.le_succ _)).1.2

/-- The regular bandwidth is selected first. The clock and all the
additional physical tests then use literally the same dyadic starts. -/
structure RegisteredClockStarts (a : Canonical.BH.Pair J) (A : ScheduleInputs)
    (extra : StageSchedule A → ScheduleInputs) where
  early : StageSchedule A
  q : ℕ → ℕ
  bandwidthStart : ∀ n, early.start n = r (q n)
  bandwidthGap : ∀ n, q n + 12 ≤ q (n + 1)
  late : StageSchedule ((registeredReferenceInputs a early).addStages (extra early))
  p : ℕ → ℕ
  start : ∀ n, late.start n = r (p n)
  gap : ∀ n, p n + 12 ≤ p (n + 1)

namespace RegisteredClockStarts

variable (D : RegisteredClockStarts a A extra)

abbrev clock := D.late.leftStages
abbrev physical := D.late.rightStages

def raw : Schedule :=
  D.clock.registeredDyadicClock D.p D.start D.gap 0 registeredClockGrowth D.early.regularBand
    registeredClockGrowth_slow D.early.regularBand_slow D.early.regularBand_aperture

def schedule (N : ℕ) : Schedule :=
  Schedule.withPolygonFloor (withThroatThreshold a D.raw) N

theorem timing (N : ℕ) :
    let s := D.schedule N
    s.floor = N ∧ s.h = D.clock.clockHeight ∧ s.m = D.clock.dyadicDepth ∧
    s.band = D.early.regularBand ∧ s.Λ = registeredThroatThreshold a s ∧
    s.χ = dyadicGate s.floor ∧ mesh s ∧ Nonempty (ScheduleBounds s) := by
  intro s
  have hMesh := (D.clock.installedDyadicClockSchedule_spec D.p D.start D.gap
    (registeredBaseClock 0 registeredClockGrowth D.early.regularBand
      registeredClockGrowth_slow D.early.regularBand_slow D.early.regularBand_aperture)
    registeredClockGrowth_monotone 1 Nat.one_pos).1
  exact ⟨Nat.max_eq_left (Nat.zero_le _), rfl, rfl, rfl, rfl, rfl, hMesh,
    ⟨D.clock.clockScheduleBounds D.p D.start D.gap s rfl
      (registeredThroatThreshold_monotone a s) 1 Nat.one_pos⟩⟩

theorem reference (N k : ℕ) :
    let s := D.schedule N
    ∀ᶠ j in atTop, ReferenceActivationCost a s k j
      (r j ^ ScheduleInputs.exponent (s.m j)) :=
  StageSchedule.registeredReferencePrice a D.early D.clock D.p D.start D.gap
    (D.schedule N) rfl rfl k

theorem meetingBands (N k : ℕ) :
    let s := D.schedule N
    ∀ᶠ R : ℝ in atTop, ∀ i, active R i → ∀ j, active R j →
      s.band i ^ k ≤ r j ^ ScheduleInputs.exponent (s.m j) :=
  D.early.regularBand_paid_across D.clock D.q D.bandwidthStart D.bandwidthGap k

/-- Contemporaneous prefix and successor tests at the exact switching
radius, including all charges in both stage systems. -/
theorem transition (n : ℕ) :
    let R := D.clock.start (n + 1)
    (n + 1 + 16)^3 ≤ D.early.index R ∧ A.stage n R ∧ A.stage (n + 1) R ∧
      (extra D.early).stage n R ∧ (extra D.early).stage (n + 1) R ∧
      ∀ j ≤ n + 2, A.test j R ∧ A.overlap j R ∧ registeredReferenceTest a j R := by
  obtain ⟨hPace, hl, hr, hAll⟩ := D.early.registeredReferenceTransition D.clock n
  exact ⟨hPace, hl, hr, (D.physical.atTransition n).1, (D.physical.atTransition n).2, hAll⟩

theorem live {N : ℕ} (hN : QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N)
    {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {barrier : Barrier}
    {B : Canonical.BH.System w f J barrier} (hB : B.clock.s = D.schedule N)
    (l : Canonical.BH.IdleLaw.Live B) :
    QG.Scalar.Microscopic.PhysicalPolygonRows.Windows l.val ∧ QG.Scalar.Microscopic.PackedRadialBins.Margin l.val ∧ 100 ≤ l.val.1 := by
  apply QG.Scalar.Microscopic.PhysicalLiveCarrier.live_margins QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose_spec _ l
  rw [hB, (D.timing N).1]
  exact hN

end RegisteredClockStarts

/-- For any prescribed prior tests and any further tests depending on
the selected bandwidth, choose one clock. All sufficiently late floors
simultaneously admit every physical live polygon and every radial stage. -/
theorem exists_registeredCommonClock (a : Canonical.BH.Pair J) (A : ScheduleInputs)
    (extra : StageSchedule A → ScheduleInputs) :
    ∃ D : RegisteredClockStarts a A extra, ∀ᶠ N in atTop,
      QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose ≤ N ∧
      Nonempty (RegisteredFractionInstallation a (D.schedule N)) := by
  obtain ⟨S, q, hs, hg⟩ := existsDyadicStageSchedule A
  let base := registeredBaseClock 0 registeredClockGrowth S.regularBand
    registeredClockGrowth_slow S.regularBand_slow S.regularBand_aperture
  obtain ⟨T, p, hStart, hGap, hInstall⟩ :=
    exists_registeredFractionSelection a base ((registeredReferenceInputs a S).addStages (extra S))
  exact ⟨⟨S, q, hs, hg, T, p, hStart, hGap⟩,
    (eventually_ge_atTop QG.Scalar.Microscopic.PhysicalLiveCarrier.exists_floor.choose).and hInstall⟩

end QG.Scalar.Integration
