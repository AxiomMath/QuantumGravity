import QG.Scalar.Integration.Operations.Schedule
import QG.Scalar.Measurements.Survey.Apparatus.SlotProfile

/-! The actual normal and calibration slots on every selected schedule prefix. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel.Lab Canonical.Timing

/-- At each stage the programs and checks share one dyad and one multiple of
four links. Physical installation tests remain in `ScheduleInputs`. -/
structure LabCalendar where
  level : ℕ → ℕ
  quarter : ℕ → ℕ
  quarter_pos : ∀ n, 0 < quarter n

namespace LabCalendar
variable (C : LabCalendar)

def span (n : ℕ) : ℝ := 2 ^ C.level n

def links (n : ℕ) : ℕ := 4 * C.quarter n

theorem span_pos (n : ℕ) : 0 < C.span n := by
  unfold span
  positivity

theorem links_ge (n : ℕ) : 4 ≤ C.links n := by
  unfold links
  have := C.quarter_pos n
  omega

/-- Both presets use the same slot profiles. The full support and exact
half-progress check refer to each program's own slot on that calendar. -/
def Rates (n : ℕ) {ι : Type} (W : Wiring ι) (side : Rails ι) : Prop :=
  let S := C.span n
  let N := C.links n
  ∀ preset : Preset, ∀ a ∈ (match preset with
    | .inl s => commands s S N
    | .inr z => (z.steps W side S N).map Prod.snd),
    slotRate S a (QG.Scalar.Laboratory.slotProfile S a) ∧
      ∀ u, progress (QG.Scalar.Laboratory.slotProfile S a) u = 1 / 2 ↔ S * u = a.1

theorem rates (n : ℕ) {ι : Type} (W : Wiring ι) (side : Rails ι) : C.Rates n W side := by
  intro preset a ha
  have h : QG.Scalar.Laboratory.InteriorSlot (C.span n) a := by
    cases preset with
    | inl s => exact QG.Scalar.Laboratory.main_commands_interior s (C.span_pos n) (C.links_ge n) ha
    | inr z => exact QG.Scalar.Laboratory.calibration_commands_interior z W side (C.span_pos n) (C.links_ge n) ha
  exact ⟨QG.Scalar.Laboratory.slotProfile_rate (C.span_pos n) h, QG.Scalar.Laboratory.slotProfile_midpoint h⟩

theorem ratesAtSelectedStage {A : ScheduleInputs} (S : StageSchedule A)
    {ι : Type} (W : Wiring ι) (side : Rails ι) :
    ∀ᶠ r in atTop, ∀ j ≤ S.index r + 1, A.test j r ∧ A.overlap j r ∧ C.Rates j W side := by
  filter_upwards [S.indexEventually] with r hr j hj
  exact ⟨(hr.2.1 j hj).1, (hr.2.1 j hj).2, C.rates j W side⟩

theorem ratesAtTransition {A : ScheduleInputs} (S : StageSchedule A)
    {ι : Type} (W : Wiring ι) (side : Rails ι) (n : ℕ) :
    A.stage n (S.start (n + 1)) ∧ A.stage (n + 1) (S.start (n + 1)) ∧
      C.Rates n W side ∧ C.Rates (n + 1) W side :=
  ⟨(S.atTransition n).1, (S.atTransition n).2, C.rates n W side, C.rates (n + 1) W side⟩

end LabCalendar

namespace StageSchedule
variable {A : ScheduleInputs} (S : StageSchedule A)

theorem prefixClockCost :
    ∀ ε > (0 : ℝ), ∀ᶠ r in atTop, ∀ j ≤ S.index r + 1,
      ScheduleInputs.clockSpeed (S.index r) r * |A.cost j r| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [S.indexEventually, S.indexTop.eventually_ge_atTop N] with r hr hi j hj
  apply (A.clockSpeed_mul_cost hr hj).trans_lt
  have h := hN.trans_le ((Nat.cast_le.mpr hi).trans hr.2.2.2.2)
  rw [one_div] at h
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hr.1)
    (ScheduleInputs.exponent (S.index r))
  rw [← inv_inv ε]
  exact (inv_lt_inv₀ hp (inv_pos.mpr hε)).mpr h

end StageSchedule

end QG.Scalar.Integration
