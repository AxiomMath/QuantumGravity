import QG.Scalar.Measurements.Stations.Recovery.StationBandLocalWait
import QG.Scalar.Measurements.Stations.Recovery.StationBandInstalled
import QG.Scalar.Measurements.Stations.Writing.StationWriterBand

/-! Locality of the compressed band data test on the two stocks and the idle. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

open private stationEquipmentEntry_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationEquipmentLab_commute from QG.Scalar.Measurements.Stations.Writing.StationEquipmentLabs
open private stationOrdinaryCommand_commute_equipment
  from QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand
open private patch_adjoint_commute_left from QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl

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

/-- Locality on the full rest carrier, including the idle. -/
def BandLocal (j : Fin k.s) (F : Op B.rest) : Prop :=
  (∀ X, Commute F (B.U.right.pull X)) ∧
  (∀ p : WT → Prop,
    (∀ a b, (∀ t, t.2.1 ≠ j → a.1.1 t = b.1.1 t) →
      (∀ t, t.1 ≠ j → a.1.2 t = b.1.2 t) →
      (∀ t, t ≠ j → a.2 t = b.2 t) → (p a ↔ p b)) →
    Commute F (B.U.left.pull (B.X.left.pull (stationTagTest p)))) ∧
  (∀ p : RT → Prop,
    (∀ a b, (∀ t, t.2.1 ≠ j → a.1.1 t = b.1.1 t) →
      (∀ t, t.1 ≠ j → a.1.2 t = b.1.2 t) →
      (∀ t, t.1 ≠ j → a.2 t = b.2 t) → (p a ↔ p b)) →
    Commute F (B.U.left.pull (B.X.right.pull (stationTagTest p)))) ∧
  ∀ i : k.Ports, i.2.1 ≠ j → ∀ n m, Commute F (B.U.left.pull (B.X.left.pull
    (stationNumberMove (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit) i n m)))

/-- Compressing the single-band reader-writer sandwich at the field vacuum
preserves every spectator commutation. -/
theorem bandLocalTags (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (M : Mask) (r : ↥T.records) (j : Fin k.s) (U V : ℝ → Unitary Y Y)
    (hU : StationSolution (B.writeDrive sh sectors basis hx j) 0 U)
    (hV : StationSolution (fun s => B.J₁.left.pull (∑ t, stationReaderCommand sh sectors basis hx
      (B.calibrated sh sectors basis hx) β B.scale r.val M (j,t) s)) T.finish V)
    (E : Op B.readLab.equipment)
    (hE : ∀ p : RT → Prop,
      (∀ a b, (∀ i, i.2.1 ≠ j → a.1.1 i = b.1.1 i) →
        (∀ i, i.1 ≠ j → a.1.2 i = b.1.2 i) →
        (∀ i, i.1 ≠ j → a.2 i = b.2 i) → (p a ↔ p b)) →
      Commute (stationTagTest p) E) (t u : ℝ) :
    B.BandLocal j (stationVacuum x B.R (sandwich (unitaryOp (V u) * unitaryOp (U t))
      (B.R.right.pull (B.U.left.pull (B.X.right.pull E))))) := by
  let liftW (Z : Op B.writeLab.equipment) := B.U.left.pull (B.X.left.pull Z)
  let liftR (Z : Op B.readLab.equipment) := B.U.left.pull (B.X.right.pull Z)
  let readCmd (l : Fin 5 × Fin A.layout.rows) (s : ℝ) :=
    stationReaderCommand sh sectors basis hx (B.calibrated sh sectors basis hx)
      β B.scale r.val M (j,l) s
  let readDrive (s : ℝ) := B.J₁.left.pull (∑ l, readCmd l s)
  let ho := Cutoffs.vacuumNorm x.D
  have hCross (Z : Op B.writeLab.equipment) (X : Op B.readLab.equipment) :
      Commute (liftW Z) (liftR X) :=
    stationPrefixIdle_commute B.U (Records.split_commute B.X Z X)
  have hWriterDisjoint (K : Op B.rest) (hK : ∀ Z, Commute K (liftW Z)) (s : ℝ) :
      Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull K) := by
    unfold writeDrive
    apply stationEquipmentLab_commute x.o ho B.writeLab.split B.J₀
    · intro X
      rw [← B.field₀ X]
      exact (Records.split_commute B.R X K).symm
    · intro Z
      rw [← B.equip₀ Z]
      exact stationPrefixIdle_commute (Records.swapLegs B.R) (hK Z)
  have hReaderDisjoint (K : Op B.rest) (hK : ∀ Z, Commute K (liftR Z)) (s : ℝ) :
      Commute (readDrive s) (B.R.right.pull K) := by
    unfold readDrive
    apply stationEquipmentLab_commute x.o ho B.readLab.split B.J₁
    · intro X
      rw [← B.field₁ X]
      exact (Records.split_commute B.R X K).symm
    · intro Z
      rw [← B.equip₁ Z]
      exact stationPrefixIdle_commute (Records.swapLegs B.R) (hK Z)
  have hWriterLocal (X : Op B.writeLab.equipment)
      (hX : ∀ s, Commute (pullOp (stationCopyBattery B.writeLab L 0 s) (B.writeExchange j).cut)
        (B.writeLab.split.right.pull X)) (s : ℝ) :
      Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull (liftW X)) := by
    change Commute _ (B.R.right.pull (B.U.left.pull (B.X.left.pull X)))
    rw [B.equip₀ X]
    unfold writeDrive
    apply stationPrefixIdle_commute B.J₀
    apply stationOrdinaryCommand_commute_equipment
    · exact (B.writeReturn sh sectors basis hx j s).equipment
    · exact hX s
  have hReaderLocal (X : Op B.readLab.equipment)
      (hX : ∀ l s, Commute (pullOp (stationCopyBattery B.readLab L T.finish s)
        ((B.calibrated sh sectors basis hx).programV M r.val (j,l)))
        (B.readLab.split.right.pull X)) (s : ℝ) :
      Commute (readDrive s) (B.R.right.pull (liftR X)) := by
    change Commute (B.J₁.left.pull (∑ l, readCmd l s))
      (B.R.right.pull (B.U.left.pull (B.X.right.pull X)))
    rw [B.equip₁ X, map_sum]
    apply Commute.sum_left
    intro l _
    apply stationPrefixIdle_commute B.J₁
    unfold readCmd stationReaderCommand
    apply stationOrdinaryCommand_commute_equipment
    · exact (stationDateReturn sh sectors basis hx B.readLab S (P.z β.val) B.scale
        (D.date r.val (j,l)) (D.frame r.val (j,l)) (A.layout.group (j,l)) s).equipment
    · exact hX l s
  have hCompression (K : Op B.rest) (hTest : Commute (liftR E) K)
      (hWrite : ∀ s, Commute (B.writeDrive sh sectors basis hx j s) (B.R.right.pull K))
      (hRead : ∀ s, Commute (readDrive s) (B.R.right.pull K)) :
      Commute (stationVacuum x B.R (sandwich (unitaryOp (V u) * unitaryOp (U t))
        (B.R.right.pull (liftR E)))) K := by
    let test := B.R.right.pull K
    have hUt := hU.commutes test hWrite t
    have hVu := hV.commutes test hRead u
    have hAdj : Commute (unitaryOp (V u) * unitaryOp (U t)).adjoint test := by
      change Commute ((unitaryOp (V u)).comp (unitaryOp (U t))).adjoint test
      rw [ContinuousLinearMap.adjoint_comp]
      exact (patch_adjoint_commute_left (U t) test hUt).mul_left
        (patch_adjoint_commute_left (V u) test hVu)
    have hLift : Commute (B.R.right.pull (liftR E)) test :=
      stationPrefixIdle_commute (Records.swapLegs B.R) hTest
    apply stationEquipmentEntry_commute B.R _ x.o x.o
    change Commute ((unitaryOp (V u) * unitaryOp (U t)).adjoint *
      (B.R.right.pull (liftR E) * (unitaryOp (V u) * unitaryOp (U t)))) test
    exact hAdj.mul_left (hLift.mul_left (hVu.mul_left hUt))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    have hIdle (Z : Op B.stock) : Commute (B.U.left.pull Z) (B.U.right.pull X) :=
      Records.split_commute B.U Z X
    exact hCompression _ (hIdle _) (hWriterDisjoint _ fun Z => (hIdle (B.X.left.pull Z)).symm)
      (hReaderDisjoint _ fun Z => (hIdle (B.X.right.pull Z)).symm)
  · intro p hp
    exact hCompression _ (hCross (stationTagTest p) E).symm
      (hWriterLocal _ fun s => B.writeWait_tag j s p hp)
      (hReaderDisjoint _ (hCross (stationTagTest p)))
  · intro p hp
    have hTagE := hE p hp
    exact hCompression _
      (stationPrefixIdle_commute B.U (stationPrefixIdle_commute (Records.swapLegs B.X) hTagE.symm))
      (hWriterDisjoint _ fun Z => (hCross Z (stationTagTest p)).symm)
      (hReaderLocal _ fun l s => B.readWait_tag sh sectors basis hx M r.val j l s p hp)
  · intro i hi n m
    let move := stationNumberMove (stationEquipmentColumns k.Ports (Key k) (Fin k.s) Unit) i n m
    exact hCompression _ (hCross move E).symm
      (hWriterLocal move fun s => B.writeWait_numberMove j s i hi n m)
      (hReaderDisjoint _ (hCross move))

/-- A test in the number algebra of this band satisfies the tag criterion. -/
theorem bandLocal (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (M : Mask) (r : ↥T.records) (j : Fin k.s) (U V : ℝ → Unitary Y Y)
    (hU : StationSolution (B.writeDrive sh sectors basis hx j) 0 U)
    (hV : StationSolution (fun s => B.J₁.left.pull (∑ t, stationReaderCommand sh sectors basis hx
      (B.calibrated sh sectors basis hx) β B.scale r.val M (j,t) s)) T.finish V)
    (E : Op B.readLab.equipment)
    (hE : ∀ X : Op B.readLab.equipment,
      (∀ i : A.layout.Ports, i.2.1 = j → ∀ n m, Commute X (stationNumberMove
        (stationEquipmentColumns A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)) i n m)) →
      Commute X E) (t u : ℝ) :
    B.BandLocal j (stationVacuum x B.R (sandwich (unitaryOp (V u) * unitaryOp (U t))
      (B.R.right.pull (B.U.left.pull (B.X.right.pull E))))) := by
  refine B.bandLocalTags sh sectors basis hx M r j U V hU hV E ?_ t u
  intro p hp
  apply hE
  intro i hi n m
  apply stationTagTest_move p i _ n m
  intro a b hn hf hs
  apply hp a b
  · intro l hl
    exact hn l (fun h => hl ((congrArg (fun v : A.layout.Ports => v.2.1) h).trans hi))
  · intro l _
    rw [hf]
  · intro l _
    rw [hs]

end StationSharpRows

end QG.Scalar.Measurements.Stations
