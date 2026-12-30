import QG.Scalar.Measurements.Stations.Recovery.PilotPlanRecords
import QG.Scalar.Measurements.Survey.Estimation.PilotPredictionCalibrated
import QG.Scalar.Measurements.Survey.Estimation.PilotTotal

/-! The canonical enabled pilot from a common schedule and finite physical tables. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record prefixRecord levels probeShape)
open QG.Canonical.StationSources (Annulus PilotSite)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- Physical inputs for the enabled pilot. Dates are fixed across the grid
and the arm, launch and site data use the same predicted point. -/
structure PilotPlanTable (D : PilotPrediction w P N L C) where
  disk : Fin 5
  shape : probeShape D.h₀
  design : PilotSettings.Design
  separated : ∀ i j, i < j → 2*D.K i < D.K j
  ready : ℝ
  finish : ℝ
  start : Fin 6 → ℝ
  stop : Fin 6 → ℝ
  ready_nonneg : 0 ≤ ready
  finish_lt : finish < P.time
  dates : ∀ i, ready ≤ start i ∧ stop i ≤ finish
  schedule : ∀ i j, i < j → stop i ≤ start j
  arm_dates : ∀ i (u : ↥D.grid), (D.arms i u.val).start = start i ∧ (D.arms i u.val).stop = stop i
  launch : Fin 6 → ↥D.grid → Space3 × Space3
  sites : Fin 6 → ↥D.grid → PilotSite w
  bands : Fin 6 → Annulus
  angularSeparated : Pairwise fun i j => Disjoint (bands i).band (bands j).band
  localizationError : ℝ
  localizationNonneg : 0 ≤ localizationError
  window : ∀ i (u : ↥D.grid),
    Window P disk N C (D.K i) localizationError D.h₀ design i (D.arms i u.val)
      u.val (launch i u) (sites i u) (bands i)

namespace PilotPrediction

def predictedGridPoint (D : PilotPrediction w P N L C) (i : Fin 6) (r : Record) : ↥D.grid :=
  ⟨D.predict i r, D.predict_mem_grid i r⟩

theorem predictedGridPoint_prefix (D : PilotPrediction w P N L C) (i : Fin 6) (r : Record) :
    D.predictedGridPoint i r = D.predictedGridPoint i (prefixRecord r i) :=
  Subtype.ext (D.predict_prefix i r)

end PilotPrediction

namespace PilotPlanTable

variable {D : PilotPrediction w P N L C} (A : PilotPlanTable D)

private theorem arm_levels_at (A : PilotPlanTable D) (i : Fin 6) (u : ↥D.grid) :
    (D.arms i u.val).P = levels N i (D.K i) :=
  (A.window i u).1

/-- The installed plan uses the literal arms and readouts at the causal
prediction on each natural record, including the padded records. -/
def plan : PilotPlan w P N L C where
  disk := A.disk
  h₀ := D.h₀
  shape := A.shape
  design := A.design
  K := D.K
  separated := A.separated
  arms := fun i r => D.arms i (D.predict i r)
  adaptive := D.arms_prefix
  ready := A.ready
  finish := A.finish
  schedule := fun r i j hij => calc
    (D.arms i (D.predict i r)).stop = A.stop i := (A.arm_dates i (D.predictedGridPoint i r)).2
    _ ≤ A.start j := A.schedule i j hij
    _ = (D.arms j (D.predict j r)).start := (A.arm_dates j (D.predictedGridPoint j r)).1.symm
  predict := D.predict
  launch := fun i r => A.launch i (D.predictedGridPoint i r)
  sites := fun i r => A.sites i (D.predictedGridPoint i r)
  bands := A.bands
  angularSeparated := A.angularSeparated
  localizationError := A.localizationError
  localizationNonneg := A.localizationNonneg
  limits := ⟨A.ready_nonneg, A.finish_lt, fun i r => by
    have hd := A.arm_dates i (D.predictedGridPoint i r)
    exact ⟨hd.1.symm ▸ (A.dates i).1, hd.2.symm ▸ (A.dates i).2,
      A.window i (D.predictedGridPoint i r)⟩⟩
  permit := fun _ _ => true
  prefixLaw := fun i r => ⟨D.predict_prefix i r,
    congrArg (A.launch i) (D.predictedGridPoint_prefix i r), rfl⟩
  sitePrefix := fun i r => congrArg (A.sites i) (D.predictedGridPoint_prefix i r)
  records := enabledPilotRecords N D.K
  all := fun r => by
    have hCount : ∀ i, (D.arms i (D.predict i r)).P = levels N i (D.K i) := fun i =>
      A.arm_levels_at i (D.predictedGridPoint i r)
    simp [mem_enabledPilotRecords, hCount]
  estimate := D.estimate
  accept := fun _ => true

theorem plan_matches : D.Matches A.plan := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem plan_arm_levels (i : Fin 6) (r : Record) : (A.plan.arms i r).P = levels N i (D.K i) :=
  A.arm_levels_at i (D.predictedGridPoint i r)

theorem plan_arm_dates (i : Fin 6) (r : Record) :
    (A.plan.arms i r).start = A.start i ∧ (A.plan.arms i r).stop = A.stop i :=
  A.arm_dates i (D.predictedGridPoint i r)

theorem plan_mem_records (r : Record) : r ∈ A.plan.records ↔ ∀ i, r i < levels N i (D.K i) :=
  mem_enabledPilotRecords

theorem plan_card_records : A.plan.records.card = ∏ i, levels N i (D.K i) :=
  card_enabledPilotRecords N D.K

theorem plan_authorized (i : Fin 6) (r : Record) : A.plan.authorized i r :=
  ⟨rfl, fun _ _ => rfl⟩

theorem plan_resultCount (i : Fin 6) (r : Record) :
    PilotAdmission.resultCount A.plan i r = levels N i (D.K i) := by
  rw [PilotAdmission.resultCount, ite_eq_left (A.plan_authorized i r), A.plan_arm_levels]

theorem plan_no_veto (r : Record) : ¬ A.plan.vetoed r := by
  simp [PilotPlan.vetoed, plan]

theorem plan_total : A.plan.total := pilot_total A.plan

end PilotPlanTable
end QG.Scalar.Measurements.Stations
