import QG.Scalar.Fields.Flight.Instruments.FlightPilotBranch
import QG.Scalar.Measurements.Stations.Writing.StationCopyConditional

/-! Telescope the authorized physical pilot branches in their clock order. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations
open ScalarModel.Stations (prefixRecord)
open QG.Scalar.Measurements.Stations (pilotOrdinaryBranch stationPilotAtoms)

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The complete authorized outcome equals the padded ordinary branch word
in the final entrance picture, up to a single unit phase. -/
theorem flight_pilot_outcome {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {χ : Test} {b l C : ℝ} {H : Harmonics}
    {P : Prior e χ b H} {N : ℕ} (hl : 0 < l) (z : Label)
    (T : PilotPlan w P N l C) (r : ScalarModel.Stations.Record) (he : ∀ i, T.authorized i r) :
    let E := fun s => (entrance w z l).trans (x.wait (l*s))
    let U := fun i q j => flightPilotLevel z (T.arms i q) j (T.arms i q).stop
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ T.outcome r * unitaryOp (E T.ready) =
      φ • (unitaryOp (E T.finish) * ((List.finRange 6).reverse.map (stationPilotAtoms T U r)).prod) := by
  intro E U
  let a (i : Fin 6) := T.arms i r
  let last (i : Fin 6) := if i.val = 0 then T.ready else (a ⟨i.val-1, by omega⟩).stop
  let Q (s : ℝ) := unitaryOp (E s)
  let W (s t : ℝ) := unitaryOp (x.wait (l*(s-t)))
  let B (i : Fin 6) := T.stage i r * W (a i).start (last i)
  let S (i : Fin 6) := stationPilotAtoms T U r i
  have hWait (s t : ℝ) : W s t * Q t = Q s := by
    apply ContinuousLinearMap.ext
    intro v
    change x.D.S.act (.wait (l*(s-t))) (x.D.S.act (.wait (l*t)) (entrance w z l v)) =
      x.D.S.act (.wait (l*s)) (entrance w z l v)
    rw [x.D.S.wait_add, mul_sub, sub_add_cancel]
  have hPadded (i : Fin 6) :
      pilotOrdinaryBranch (a i) (fun j => flightPilotLevel z (a i) j (a i).stop) (r i) =
        S i := by
    exact congrArg (fun A : Arm w l =>
      pilotOrdinaryBranch A (fun j => flightPilotLevel z A j A.stop) (r i)) (T.adaptive i r)
  have hBranch (i : Fin 6) :
      ∃ ψ : ℂ, ‖ψ‖ = 1 ∧ (a i).branch (r i) * Q (a i).start =
        ψ • (Q (a i).stop * S i) := by
    obtain ⟨ψ, hψ, hn⟩ := flight_pilot_branch hl z (a i)
    exact ⟨ψ, hψ, (hn (r i)).trans (congrArg (fun D : Op x.H =>
      ψ • (Q (a i).stop * D)) (hPadded i))⟩
  choose ψ hψ hBranch using hBranch
  have hStep (i : Fin 6) : B i * Q (last i) = ψ i • (Q (a i).stop * S i) := by
    change (T.stage i r * W (a i).start (last i)) * Q (last i) = _
    rw [mul_assoc, hWait, PilotPlan.stage, ite_eq_left (he i)]
    exact hBranch i
  have hTail (i : Fin 6) (D : Op x.H) :
      B i * (Q (last i) * D) = ψ i • (Q (a i).stop * (S i * D)) := by
    rw [← mul_assoc, hStep, smul_mul_assoc, mul_assoc]
  have h0 : B 0 * Q T.ready = ψ 0 • (Q (a 0).stop * S 0) := hStep 0
  have h1 (D : Op x.H) :
      B 1 * (Q (a 0).stop * D) = ψ 1 • (Q (a 1).stop * (S 1 * D)) := hTail 1 D
  have h2 (D : Op x.H) :
      B 2 * (Q (a 1).stop * D) = ψ 2 • (Q (a 2).stop * (S 2 * D)) := hTail 2 D
  have h3 (D : Op x.H) :
      B 3 * (Q (a 2).stop * D) = ψ 3 • (Q (a 3).stop * (S 3 * D)) := hTail 3 D
  have h4 (D : Op x.H) :
      B 4 * (Q (a 3).stop * D) = ψ 4 • (Q (a 4).stop * (S 4 * D)) := hTail 4 D
  have h5 (D : Op x.H) :
      B 5 * (Q (a 4).stop * D) = ψ 5 • (Q (a 5).stop * (S 5 * D)) := hTail 5 D
  have hFinish (D : Op x.H) :
      W T.finish (a 5).stop * (Q (a 5).stop * D) = Q T.finish * D := by
    rw [← mul_assoc, hWait]
  let φ := [ψ 0, ψ 1, ψ 2, ψ 3, ψ 4, ψ 5].prod
  refine ⟨φ, ?_, ?_⟩
  · simp only [φ, List.prod_cons, List.prod_nil, norm_mul, hψ, mul_one]
  · change (W T.finish (a 5).stop * [B 5, B 4, B 3, B 2, B 1, B 0].prod) *
        Q T.ready = φ • (Q T.finish * [S 5, S 4, S 3, S 2, S 1, S 0].prod)
    simp only [φ, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
      h0, mul_smul_comm, h1, h2, h3, h4, h5, smul_smul, hFinish]

end QG.Scalar.Fields
