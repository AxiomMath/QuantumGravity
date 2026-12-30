import QG.Scalar.Measurements.Survey.Rim.PilotChosenPlanArms
import QG.Scalar.Measurements.Survey.Estimation.PilotPlanTable

/-! The enabled pilot on the actual finite grid and literal registered rows. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings
open ScalarModel.Stations (Record frequency levels)
open QG.Scalar.Laboratory.NativePilotAdmission (pilotRegisterSample)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
  {D : Design} {κ : Fin 6 → ℝ} {N : ℕ} {t₀ L C d d' separation M ε : ℝ}
  {A : PilotChosenSchedule D κ N t₀ C}
  {B : PilotChosenBands N C d d' separation (fun i => κ i * frequency N i) M}
  {disk : Fin 5}

variable (S : History → Tangent) (rim : P.box)
  (rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) → PilotChosenGridArm w L A B disk ε i u.val)

/-- The prediction algorithm only evaluates actual grid rows. The row at
the rim prediction extends the arm function to the rest of the box. -/
def pilotChosenPrediction : PilotPrediction w P N L C where
  S := S
  arms i u :=
    if hu : u ∈ pilotGrid N rim then (rows i ⟨u,hu⟩).arm
    else (rows i ⟨rim,rim_mem_pilotGrid N rim⟩).arm
  K := fun i => κ i * frequency N i
  h₀ := pilotChosenPulse
  rim := rim
  cap_pos := A.constant_pos
  carrier_pos := B.carrierPositive

theorem pilotChosenPrediction_arm (i : Fin 6) (u : ↥(pilotGrid N rim)) :
    (pilotChosenPrediction S rim rows).arms i u.val = (rows i u).arm := by
  exact dite_eq_left u.property

/-- The canonical table installs exactly the selected arm, launch and
site at each causal predicted grid point. -/
def pilotChosenPlanTable (hTime : t₀ < P.time) (hε : 0 ≤ ε) :
    PilotPlanTable (pilotChosenPrediction S rim rows) where
  disk := disk
  shape := pilotChosenPulse_shape
  design := D
  separated := fun i j hij =>
    (mul_le_mul_of_nonneg_right (le_max_left 2 separation) (B.carrierPositive i).le).trans_lt
      (B.separated i j hij)
  ready := A.ready
  finish := A.finish
  start := A.start
  stop := A.stop
  ready_nonneg := A.ready_pos.le
  finish_lt := A.finish_lt.trans hTime
  dates := fun i => ⟨(A.ready_lt_start i).le, (A.stop_lt_finish i).le⟩
  schedule := fun i j hij => (A.ordered i j hij).le
  arm_dates := fun i u => by
    rw [pilotChosenPrediction_arm S rim rows i u]
    exact ⟨(rows i u).start_eq, (rows i u).stop_eq⟩
  launch := fun i u => (rows i u).launch
  sites := fun i u => (rows i u).site
  bands := B.bands
  angularSeparated := B.angularSeparated
  localizationError := ε
  localizationNonneg := hε
  window := fun i u => by
    rw [pilotChosenPrediction_arm S rim rows i u]
    exact (rows i u).window

/-- The actual row on any natural history, including the padded history
and histories outside the set of possible readings. -/
def pilotChosenPredictedRow (i : Fin 6) (r : Record) :
    PilotChosenGridArm w L A B disk ε i ((pilotChosenPrediction S rim rows).predict i r) :=
  rows i ((pilotChosenPrediction S rim rows).predictedGridPoint i r)

theorem pilotChosenPlan_row (hTime : t₀ < P.time) (hε : 0 ≤ ε) (i : Fin 6) (r : Record) :
    let T := (pilotChosenPlanTable S rim rows hTime hε).plan
    let row := pilotChosenPredictedRow S rim rows i r
    T.arms i r = row.arm ∧ T.launch i r = row.launch ∧ T.sites i r = row.site := by
  exact ⟨pilotChosenPrediction_arm S rim rows i
    ((pilotChosenPrediction S rim rows).predictedGridPoint i r), rfl, rfl⟩

theorem pilotChosenPlan_sample (hTime : t₀ < P.time) (hε : 0 ≤ ε) (i : Fin 6) (r : Record) :
    let a := (pilotChosenPlanTable S rim rows hTime hε).plan.arms i r
    a.sample = pilotRegisterSample ∧
      ∀ j : Fin a.P, a.weights j = pilotRegisterSample ((j.val : ℝ) / a.P) /
        Real.sqrt (∑ k : Fin a.P, pilotRegisterSample ((k.val : ℝ) / a.P)^2) := by
  dsimp only
  have ha := (pilotChosenPlan_row S rim rows hTime hε i r).1
  rw [ha]
  exact ⟨(pilotChosenPredictedRow S rim rows i r).sample_eq,
    (pilotChosenPredictedRow S rim rows i r).weights_eq⟩

/-- The enabled plan has the Cartesian product of the six rounded
registers, the same causal fit, and a total literal instrument. -/
theorem pilotChosenPlan_total (hTime : t₀ < P.time) (hε : 0 ≤ ε) :
    let Q := pilotChosenPlanTable S rim rows hTime hε
    let T := Q.plan
    T.total ∧ (pilotChosenPrediction S rim rows).Matches T ∧
      (∀ r : Record, r ∈ T.records ↔ ∀ i, r i < levels N (i : Fin 6) (κ i * frequency N i)) ∧
      (∀ i r, T.authorized i r) ∧
      ((N : ℝ)/C ≤ (B.dataBand.low : ℝ) ∧ (B.dataBand.high : ℝ) ≤ C*N) ∧
      (∀ i, Disjoint B.dataBand.band (T.bands i).band) :=
  ⟨(pilotChosenPlanTable S rim rows hTime hε).plan_total,
    (pilotChosenPlanTable S rim rows hTime hε).plan_matches,
    (pilotChosenPlanTable S rim rows hTime hε).plan_mem_records,
    (pilotChosenPlanTable S rim rows hTime hε).plan_authorized, B.dataDegrees, B.pilotApart⟩

end QG.Scalar.Measurements.Stations
