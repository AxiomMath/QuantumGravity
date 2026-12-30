import QG.Scalar.Measurements.Stations.Recovery.StationEncodedStock
import QG.Scalar.Measurements.Stations.Readout.StationReader
import QG.Scalar.Measurements.Stations.Recovery.PilotPlanRecords
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! The terminal writer and reader share a field and an idle register. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Recognition
open QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record levels)
open QG.Scalar.Records (swapLegs)

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {C₅ : Encoder}

/-- Fix one common Hilbert space for the calibrated equipment and
the message input across all writer battery levels. -/
theorem stationTerminalSplits (A : Slots P k) (E : Code k C₅) (records : Finset Record) :
    let W₀ := StationEquipment k.Ports (Key k) (Fin k.s) Unit
    let W₁ := fun r => StationEquipment A.layout.Ports A.layout.Keys
      (StationRows.Group k A.layout.rows) (StationReaderSlot r)
    ∃ (K I V Y : Hilbert) (U : Split K I V) (R : Split x.H V Y)
      (z : ℕ → I.E) (write : Op W₀ → Op Y) (read : ∀ r, Op (W₁ r) → Op Y)
      (enter : Between k.Message Y),
      Orthonormal ℂ z ∧
      ∀ r, r = records →
        ∃ X : Split W₀ (W₁ r) K,
          (∀ B, write B = R.right.pull (U.left.pull (X.left.pull B))) ∧
          (∀ B, read r B = R.right.pull (U.left.pull (X.right.pull B))) ∧
          (∀ D : StationBatteryData (Fin k.s) Unit, ∀ v,
            enter v = R.pair x.o (U.pair (X.pair (stationEncodedIsometry D E v)
              (stationEquipmentBasis A.layout.Ports A.layout.Keys
                (StationRows.Group k A.layout.rows) (StationReaderSlot r)
                ((0,fun _ => true),fun _ => none))) (z 0))) := by
  intro W₀ W₁
  let I := StationCountRegister ℕ
  let z : ℕ → I.E := stationCountBasis ℕ
  obtain ⟨K, ⟨X⟩⟩ := hasSplit W₀ (W₁ records)
  obtain ⟨V, ⟨U⟩⟩ := hasSplit K I
  obtain ⟨Y, ⟨R⟩⟩ := hasSplit x.H V
  let read : (r : Finset Record) → Op (W₁ r) → Op Y := fun r =>
    if hr : r = records then
      cast (congrArg (fun s => Op (W₁ s) → Op Y) hr.symm)
        (fun B => R.right.pull (U.left.pull (X.right.pull B)))
    else 0
  let vacuum := stationEquipmentBasis A.layout.Ports A.layout.Keys
    (StationRows.Group k A.layout.rows) (StationReaderSlot records)
    ((0, fun _ => true), fun _ => none)
  let blankLevels : StationBatteryData (Fin k.s) Unit :=
    ⟨fun _ => (), fun _ _ _ => 0, fun _ _ _ => le_rfl⟩
  let enter : Between k.Message Y :=
    (pairWith (swapLegs R) x.o).comp ((pairWith U (z 0)).comp
      ((pairWith X vacuum).comp (stationEncodedIsometry blankLevels E).toContinuousLinearMap))
  refine ⟨K, I, V, Y, U, R, z, fun B => R.right.pull (U.left.pull (X.left.pull B)),
    read, enter, (stationCountBasis ℕ).orthonormal, ?_⟩
  intro r hr
  subst r
  refine ⟨X, fun _ => rfl, fun B => ?_, ?_⟩
  · simp [read]
  · intro D v
    have hNominal : blankLevels.nominal = D.nominal := funext fun _ => Subsingleton.elim _ _
    change R.pair x.o (U.pair (X.pair (stationEncodedIsometry blankLevels E v) vacuum) (z 0)) = _
    rw [stationEncodedIsometry_apply, stationEncodedIsometry_apply, hNominal]

/-- Fully authorized plans with fixed carriers have the same record finset
at every length and cap. -/
theorem stationTerminalMenu (w : Field x) (P : Prior e χ b H) (N : ℕ) (κ : Fin 6 → ℝ) :
    ∃ records : Finset Record, ∀ {L C : ℝ} (T : PilotPlan w P N L C),
      (∀ i, T.K i = κ i*ScalarModel.Stations.frequency N i) →
      (∀ i r, T.authorized i r) → T.records = records := by
  refine ⟨enabledPilotRecords N (fun i => κ i * ScalarModel.Stations.frequency N i), ?_⟩
  intro L C T hK hAuth
  ext r
  rw [T.all, mem_enabledPilotRecords]
  have hLevels (i : Fin 6) : (T.arms i r).P = levels N i (κ i * ScalarModel.Stations.frequency N i) :=
    ((T.limits.2.2 i r).2.2.1 : (T.arms i r).P = levels N i (T.K i)).trans
      (congrArg (levels N i) (hK i))
  refine forall_congr' fun i => ?_
  have hPermit : T.permit i r = true ∧ ∀ j < i, T.permit j r = true := hAuth i r
  rw [ite_eq_left hPermit, hLevels i]

end QG.Scalar.Measurements.Stations
