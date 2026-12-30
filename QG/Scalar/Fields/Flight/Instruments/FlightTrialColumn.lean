import QG.Scalar.Fields.Flight.Instruments.FlightPilotPicture
import QG.Scalar.Measurements.Stations.Writing.StationTrialChange

/-! The authorized trial comparison at each reached input, with one
coordinate phase for the whole pilot outcome. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Price the writer, pilot and reader changes in order, while keeping
the phase supplied by the physical pilot for every input. -/
theorem flight_trial_column {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} {K Y : Hilbert} (J : Split x.H K Y)
    (hl : 0 < l) (z : Label) (T : PilotPlan w P N l C)
    (r : ScalarModel.Stations.Record) (he : ∀ i, T.authorized i r)
    (U : ∀ i q, Fin (T.arms i q).P → Unitary x.H x.H)
    (W W₀ D D₀ : Unitary Y Y) (V : Set Y.E) {ε : ℝ} :
    let E := fun s => stationPrefixIdleLift J ((entrance w z l).trans (x.wait (l*s)))
    let F := fun i q j => flightPilotLevel z (T.arms i q) j (T.arms i q).stop
    let A := ((List.finRange 6).reverse.map
      (fun i => J.left.pull (stationPilotAtoms T F r i))).prod
    let Z := ((List.finRange 6).reverse.map
      (fun i => J.left.pull (stationPilotAtoms T U r i))).prod
    let B := unitaryOp D * unitaryOp (E T.finish).symm * J.left.pull (T.outcome r) *
      unitaryOp (E T.ready) * unitaryOp W
    (∀ v ∈ V, ‖W v - W₀ v‖ ≤ ε ∧ ‖A (W₀ v) - Z (W₀ v)‖ ≤ ε ∧
      ‖D (Z (W₀ v)) - D₀ (Z (W₀ v))‖ ≤ ε) →
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v ∈ V, ‖B v - φ • stationOrdinaryTrial J T U r D₀ W₀ v‖ ≤ 3*ε := by
  intro E F A Z B h
  obtain ⟨hA, φ, hφ, hPicture⟩ := flight_pilot_picture J hl z T r he
  change ‖A‖ ≤ 1 at hA
  change J.left.pull (T.outcome r) * unitaryOp (E T.ready) =
    φ • (unitaryOp (E T.finish) * A) at hPicture
  refine ⟨φ, hφ, fun v hv => ?_⟩
  have hPhysical : B v = φ • D (A (W v)) := by
    have heval := DFunLike.congr_fun hPicture (W v)
    change J.left.pull (T.outcome r) (E T.ready (W v)) =
      φ • E T.finish (A (W v)) at heval
    change D ((E T.finish).symm (J.left.pull (T.outcome r) (E T.ready (W v)))) = _
    rw [heval, map_smul, LinearIsometryEquiv.symm_apply_apply, map_smul]
  obtain ⟨hWrite, hPilot, hRead⟩ := h v hv
  have hOrdinary : stationOrdinaryTrial J T U r D₀ W₀ v = D₀ (Z (W₀ v)) := rfl
  have hFirst : ‖D (A (W v)) - D (A (W₀ v))‖ ≤ ε := by
    rw [← map_sub D, D.norm_map, ← map_sub A]
    exact (A.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hA).trans hWrite)
  have hSecond : ‖D (A (W₀ v)) - D (Z (W₀ v))‖ ≤ ε := by
    rw [← map_sub D, D.norm_map]
    exact hPilot
  rw [hPhysical, hOrdinary, ← smul_sub, norm_smul, hφ, one_mul]
  calc
    _ ≤ ‖D (A (W v)) - D (A (W₀ v))‖ + ‖D (A (W₀ v)) - D₀ (Z (W₀ v))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + (‖D (A (W₀ v)) - D (Z (W₀ v))‖ + ‖D (Z (W₀ v)) - D₀ (Z (W₀ v))‖) :=
      add_le_add hFirst (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ ε + (ε + ε) := add_le_add (le_refl ε) (add_le_add hSecond hRead)
    _ = 3*ε := by ring

end QG.Scalar.Fields
