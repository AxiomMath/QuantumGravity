import QG.Scalar.Measurements.Laboratory.Announcement
import QG.Scalar.Measurements.Laboratory.Resolution

/-! Delivery and both comparisons for the same registered field and
placement. Only the common rule will be supplied after this experiment. -/

noncomputable section
open Filter
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson
open ScalarModel.Lab (Installation)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {ha : Assigned x f}

namespace Announcement

/-- The producer can increase the finite starting index while placing
the already chosen lists. A single placement handles all the programmes. -/
structure Placement (L : Announcement w ha) where
  first : ℕ
  active : L.start ≤ first
  atStage : ∀ j, (hj : first ≤ j) → (L.stage j (active.trans hj)).Placement

namespace Placement

variable {L : Announcement w ha} (P : L.Placement)

/-- On the finite initial segment use the same layout and the design's
spare vacuum. No aperture, fit or stress comparison is needed there. -/
private def initial (j : ℕ) :
    Installation w (StageIndex (linkCount (L.calendar.stage j))) ×
      (Canonical.Timing.Check → Bool → ℝ → Canonical.Timing.TrialShot x) :=
  let A := L.design (L.calendar.stage j)
  let E := (Equipment.exists_at w A.E.a A.E.B A.E.b A.E.hx A.E.hn
    (by unfold physicalS; positivity : 0 < physicalS j)).choose
  let σ := QG.Scalar.Laboratory.labSpareVacuumReset A.F
  (E.apparatus (fun _ => σ), E.trialShots (fun _ => σ) (fun _ => σ))

def apparatusAndShots (j : ℕ) :
    Installation w (StageIndex (linkCount (L.calendar.stage j))) ×
      (Canonical.Timing.Check → Bool → ℝ → Canonical.Timing.TrialShot x) :=
  if hj : P.first ≤ j then
    let T := (P.atStage j hj).table
    (T.apparatus, T.shots)
  else initial (L := L) j

def experiment : Experiment w where
  calendar := L.calendar
  patterns := StageTemplates.library
  m := fun j => Fintype.card (StageAddress (linkCount (L.calendar.stage j)))
  C := L.C
  positive := L.positive
  T := fun j => (P.apparatusAndShots j).1
  shots := fun j => (P.apparatusAndShots j).2

theorem selected (j : ℕ) (hj : P.first ≤ j) :
    let T := (P.atStage j hj).table
    P.experiment.T j = T.apparatus ∧ P.experiment.shots j = T.shots := by
  dsimp only [experiment, apparatusAndShots]
  rw [dite_eq_left hj]
  exact ⟨rfl, rfl⟩

theorem delivery (j : ℕ) (hj : P.first ≤ j) :
    Canonical.Timing.Delivery StageTemplates.library (P.experiment.T j) j
      (L.calendar.raw.links j) (L.calendar.q j) L.C (L.calendar.δ j) (P.experiment.shots j) := by
  obtain ⟨hT,hShots⟩ := P.selected j hj
  rw [hT, hShots, ← L.calendar.links j]
  exact (P.atStage j hj).delivery L.control (L.packets _)

theorem delivered : P.experiment.delivered :=
  (eventually_ge_atTop P.first).mono P.delivery

/-- Derive both conclusions with the same delivery, budgets and resolved histories. The
native application also requires access on that installation. -/
theorem conclusions (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (rows : ∃ B ≥ (0 : ℝ), SplitSupply x smoothing B) :
    Canonical.Laboratory w ∧
      ∀ rule, P.experiment.access rule → Canonical.NativeLab.Laboratory w rule := by
  obtain ⟨B,hB,hRows⟩ := rows
  exact P.experiment.laboratory_of_delivery S hF orders hB hRows P.delivered

end Placement
end Announcement

/-- Theorem 6 on the announced calendar, conditional on the registered
orders, the common physical placement and the fixed-frame split estimates. -/
theorem laboratory (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (ha : Assigned x f)
    (placement : (announceStages w a S B hx hF orders ha).Placement)
    (rows : ∃ K ≥ (0 : ℝ), SplitSupply x smoothing K) :
    Canonical.Laboratory w :=
  (placement.conclusions S hF orders rows).1

end QG.Scalar.Measurements.Laboratory
