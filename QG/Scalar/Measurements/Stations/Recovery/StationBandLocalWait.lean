import QG.Scalar.Measurements.Stations.Recovery.StationBandTag
import QG.Scalar.Measurements.Stations.Readout.StationProgramLocal
import QG.Scalar.Measurements.Stations.Readout.StationReaderClock

/-! Locality of the actual waited writer and calibrated reader exchanges. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows
local notation "WT" => StationBatteryTag k.Ports (Key k) (Fin k.s) Unit
local notation "RT" => StationBatteryTag A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

theorem writeWait_tag (j : Fin k.s) (s : ℝ) (p : WT → Prop)
    (hp : ∀ a b, (∀ t, t.2.1 ≠ j → a.1.1 t = b.1.1 t) →
      (∀ t, t.1 ≠ j → a.1.2 t = b.1.2 t) →
      (∀ t, t ≠ j → a.2 t = b.2 t) → (p a ↔ p b)) :
    Commute (pullOp (stationCopyBattery B.writeLab L 0 s) (B.writeExchange j).cut)
      (B.writeLab.split.right.pull (stationTagTest p)) := by
  rw [← (B.writeExchange j).program_nominal]
  apply (B.writeExchange j).program_tag (B.writer.nominal j) 0 s p
  intro a b hn hf hs
  apply hp a b _ _ hs
  · intro t ht
    exact hn t (by simpa [groupAt] using ht)
  · intro t ht
    exact hf t (fun h => ht (congrArg Prod.fst h))

theorem writeWait_numberMove (j : Fin k.s) (s : ℝ) (i : k.Ports) (hi : i.2.1 ≠ j)
    (n m : ℕ) :
    Commute (pullOp (stationCopyBattery B.writeLab L 0 s) (B.writeExchange j).cut)
      (B.writeLab.split.right.pull (stationNumberMove
        (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit) i n m)) := by
  rw [← (B.writeExchange j).program_nominal]
  exact (B.writeExchange j).program_numberMove (B.writer.nominal j) 0 s i
    (by simpa [groupAt] using hi) n m

theorem readWait_tag (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) (M : Mask) (r : Record)
    (j : Fin k.s) (l : Fin 5 × Fin A.layout.rows) (s : ℝ) (p : RT → Prop)
    (hp : ∀ a b, (∀ t, t.2.1 ≠ j → a.1.1 t = b.1.1 t) →
      (∀ t, t.1 ≠ j → a.1.2 t = b.1.2 t) →
      (∀ t, t.1 ≠ j → a.2 t = b.2 t) → (p a ↔ p b)) :
    Commute (pullOp (stationCopyBattery B.readLab L T.finish s)
      ((B.calibrated sh sectors basis hx).programV M r (j,l)))
      (B.readLab.split.right.pull (stationTagTest p)) := by
  let out := stationReaderExit T.records M r
  change Commute (pullOp (stationCopyBattery B.readLab L T.finish s)
    ((B.readExchange r (j,l)).program out)) _
  apply (B.readExchange r (j,l)).program_tag out T.finish s p
  intro a b hn hf hs
  apply hp a b
  · intro t ht
    exact hn t (fun h => ht ((A.layout.mem_group t (j,l)).mp h).1)
  · intro t ht
    exact hf t (fun h => ht (congrArg Prod.fst h))
  · intro t ht
    exact hs t (fun h => ht (congrArg Prod.fst h))

end StationSharpRows

end QG.Scalar.Measurements.Stations
