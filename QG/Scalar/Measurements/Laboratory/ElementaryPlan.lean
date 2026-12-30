import QG.Scalar.Laboratory.Communication.Controllers.UniformBudget
import QG.Scalar.Measurements.Laboratory.ElementaryRequest
import QG.Scalar.Measurements.Laboratory.SourceCut

/-! A single calendar with all its requests and disjoint projections.
The only prices used in selecting it are specified on the elementary
space, before the laboratory swap or late maps are chosen. -/

noncomputable section
open Filter

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open Scattering.RadialRegistration (base)
open Canonical.CellFrame (spatiallyEquivariant)

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4096

/-- At a fixed calendar the book's uniform readiness test is on
the original design and does not involve the later operating table. -/
def planReady (c : Constants) (P Q : ℕ → JointPrice) (A : ∀ k, StageDesign (baseField c) k)
    (b : ∀ k, Budget k) (D : Calendar) (j : ℕ) : Prop :=
  let k := D.stage j
  (b k).ready j ∧ (A k).Eligible (b k) (P k) (Q k) j

/-- Fixed unit equipment, paid widths and finite aperture bounds together
with the dyads at which every admissible continuation can run them. -/
structure PlanData {c : Constants} {x : Realized c} (w : Field x)
    (test : (∀ k, StageDesign w k) → (∀ k, Budget k) → Calendar → ℕ → Prop) where
  design : ∀ k, StageDesign w k
  budget : ∀ k, Budget k
  calendar : Calendar
  C : ℝ
  positive : 0 < C
  control : StageLighting.control ≤ C
  packets : ∀ k, confined (budget k).packet C
  start : ℕ
  separated : (eventually_projection_disjoint c).choose ≤ start
  ready : ∀ j, start ≤ j → test design budget calendar j

abbrev ElementaryPlan (c : Constants) (P Q : ℕ → JointPrice) :=
  PlanData (baseField c) (planReady c P Q)

/-- Select a stage using all the physical and operational tests. -/
theorem exists_elementaryPlan (c : Constants) (P Q : ℕ → JointPrice) :
    Nonempty (ElementaryPlan c P Q) := by
  choose A hA using exists_stageDesign (baseField c) (lateShear c) completedSectors whiteBasis rfl
  choose b hb using fun k => (A k).uniform_budget (hA k).2.1 (P k) (Q k)
  obtain ⟨D, hD⟩ := exists_calendar b (fun j k => (A k).Eligible (b k) (P k) (Q k) j)
    (Eventually.of_forall hb)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hD
  obtain ⟨C, hC, hPacket⟩ := QG.Scalar.Laboratory.packetEnvelopes_confined
  refine ⟨⟨A, b, D, max C StageLighting.control, hC.trans_le (le_max_left _ _),
    le_max_right _ _, ?_, max (eventually_projection_disjoint c).choose N, le_max_left _ _,
    fun j hj => hN j ((le_max_right _ _).trans hj)⟩⟩
  intro k i
  obtain ⟨hSupport, hMoment⟩ := hPacket (b k).width (b k).pos i
  exact ⟨hSupport.trans (Metric.ball_subset_ball (le_max_left _ _)), hMoment.trans (le_max_left _ _)⟩

def elementaryPlan (c : Constants) (P Q : ℕ → JointPrice) : ElementaryPlan c P Q :=
  Classical.choice (exists_elementaryPlan c P Q)

namespace ElementaryPlan

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)

def request (j : ℕ) (hj : Y.start ≤ j) : Request completedHilbert j :=
  let k := Y.calendar.stage j
  (Y.design k).elementaryRequest (Y.budget k) (Y.ready j hj).1.1 (Y.ready j hj).2.1

theorem equivariant (j : ℕ) (hj : Y.start ≤ j) :
    (Y.request j hj).Equivariant (ordinaryLabels (base c) j) :=
  (Y.design _).elementaryRequest_equivariant (Y.budget _) (Y.ready j hj).1.1 (Y.ready j hj).2.1

def cut (j : ℕ) : Op completedHilbert :=
  if hj : Y.start ≤ j then (Y.equivariant j hj).cut else 0

theorem tests {j : ℕ} (hj : Y.start ≤ j) :
    projection (ordinaryLabels (base c) j) (Y.cut j) ∧ (Y.request j hj).Covers (Y.cut j) ∧
      spatiallyEquivariant (base c) (Y.cut j) ∧
      spatiallyEquivariant (base c) (Y.request j hj).kernel := by
  have h := Y.equivariant j hj
  have e : Y.cut j = h.cut := by
    unfold cut
    exact dite_eq_left hj
  rw [e]
  exact ⟨h.support, h.covers, h.cut_spatial, h.spatial⟩

theorem disjoint (j k : ℕ) (hne : j ≠ k) : Y.cut j * Y.cut k = 0 := by
  by_cases hj : Y.start ≤ j
  · by_cases hk : Y.start ≤ k
    · exact (eventually_projection_disjoint c).choose_spec j (Y.separated.trans hj)
        k (Y.separated.trans hk) hne (base c) (Y.tests hj).1 (Y.tests hk).1
    · rw [show Y.cut k = 0 from dite_eq_right hk, mul_zero]
  · rw [show Y.cut j = 0 from dite_eq_right hj, zero_mul]

end ElementaryPlan

end QG.Scalar.Measurements.Laboratory
