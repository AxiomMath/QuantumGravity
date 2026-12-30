import QG.Scalar.Fields.Flight.Instruments.FlightPilotOutcome
import QG.Scalar.Fields.Flight.Instruments.FlightPilotFourier

/-! The authorized pilot outcome in the idle entrance picture. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Witness Recognition Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (prefixRecord)
open private stationLeft_mul from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem flight_pilot_picture {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} {K Y : Hilbert} (J : Split x.H K Y)
    (hl : 0 < l) (z : Label) (T : PilotPlan w P N l C)
    (r : ScalarModel.Stations.Record) (he : ∀ i, T.authorized i r) :
    let E := fun s => stationPrefixIdleLift J ((entrance w z l).trans (x.wait (l*s)))
    let U := fun i q j => flightPilotLevel z (T.arms i q) j (T.arms i q).stop
    let Z := ((List.finRange 6).reverse.map
      (fun i => J.left.pull (stationPilotAtoms T U r i))).prod
    ‖Z‖ ≤ 1 ∧ ∃ φ : ℂ, ‖φ‖ = 1 ∧
      J.left.pull (T.outcome r) * unitaryOp (E T.ready) = φ • (unitaryOp (E T.finish) * Z) := by
  intro E U Z
  let F (s : ℝ) := (entrance w z l).trans (x.wait (l*s))
  let S (i : Fin 6) := stationPilotAtoms T U r i
  have hAtom (i : Fin 6) : ‖J.left.pull (S i)‖ ≤ 1 := by
    let q := prefixRecord r i
    exact (flight_pilot_fourier (T.arms i q) J (U i q) (U i q) (r i)
      (ε := 0) le_rfl 0 (fun j => by rw [sub_self, norm_zero])).1
  have hNorm (p : List (Fin 6)) : ‖(p.map (fun i => J.left.pull (S i))).prod‖ ≤ 1 := by
    induction p with
    | nil => exact ContinuousLinearMap.norm_id_le
    | cons i p hp =>
      simp only [List.map_cons, List.prod_cons]
      exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)).trans (hAtom i)
  have hProduct (p : List (Fin 6)) :
      J.left.pull (p.map S).prod = (p.map (fun i => J.left.pull (S i))).prod := by
    induction p with
    | nil => exact J.left.total
    | cons i p hp =>
      simp only [List.map_cons, List.prod_cons]
      rw [← hp, stationLeft_mul]
  obtain ⟨φ, hφ, hOutcome⟩ := flight_pilot_outcome hl z T r he
  refine ⟨hNorm _, φ, hφ, ?_⟩
  have hPull := congrArg (fun A : Op x.H => J.left.pull A) hOutcome
  change J.left.pull (T.outcome r * unitaryOp (F T.ready)) =
    J.left.pull (φ • (unitaryOp (F T.finish) * ((List.finRange 6).reverse.map S).prod)) at hPull
  rw [map_smul, ← stationLeft_mul J (T.outcome r) (unitaryOp (F T.ready)),
    ← stationLeft_mul J (unitaryOp (F T.finish)) _, hProduct] at hPull
  simpa only [E, F, stationPrefixIdleLift_op] using hPull

end QG.Scalar.Fields
