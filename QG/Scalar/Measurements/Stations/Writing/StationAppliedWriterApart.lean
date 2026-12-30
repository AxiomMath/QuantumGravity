import QG.Scalar.Measurements.Stations.Readout.StationSharpRows
import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand
import QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand
import QG.Scalar.Measurements.Stations.Writing.StationWriterApart
import QG.Scalar.Measurements.Stations.Writing.StationFlagPreserves

/-! Equipment separation for installed writer generators and their insertion tests. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Canonical
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Boson
open QG.ScalarModel.Stations (groupAt)
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 2600000

open Records (left_of_commute swapLegs)
open private stationWriterGroups_disjoint from
  QG.Scalar.Measurements.Stations.Pulses.StationOccupationPrefix
open private stationEquipmentEntry_commute stationEquipmentCommute_iff from
  QG.Scalar.Measurements.Stations.Writing.StationEquipmentApart
open private stationOrdinaryCommand_commute_equipment from
  QG.Scalar.Measurements.Stations.Writing.StationEquipmentCommand
open private stationPull_commute from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationJoint_total from QG.Scalar.Measurements.Stations.Writing.StationFlagTests
open private StationBatteryExchange.equipmentWait from
  QG.Scalar.Measurements.Stations.Writing.StationProgramWait

private theorem stationAppliedWriterApart_right {c : Constants} {x : Realized c}
    (lab : Apparatus x) {A : Op lab.H} {Q : Op lab.equipment}
    (h : Commute A (lab.split.right.pull Q)) :
    StationEquipmentApart lab.split A (lab.split.right.pull Q) := by
  intro T hField hTest
  let E := stationEquipmentEntry lab.split T x.o x.o
  have hE : lab.split.right.pull E = T :=
    left_of_commute (swapLegs lab.split) x.o (Cutoffs.vacuumNorm x.D) T hField
  rw [← hE]
  have hTotal : Total (fun z : x.H.E => z) := by rw [totalSpan]; simp
  apply (stationEquipmentCommute_iff lab.split hTotal A E).mpr
  intro u v
  have hEntry := stationEquipmentEntry_commute lab.split h u v
  have hComm := stationPrefixIdle_commute (swapLegs lab.split) hEntry.symm
  exact (stationEquipmentEntry_commute lab.split (hTest _ hComm) x.o x.o).symm

private theorem stationAppliedWriterApart_waitLevel
    {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]
    {c : Constants} (x : Realized c) (D : StationBatteryData Group Slot)
    (key : Group → Key) {L : ℝ} (hL : 0 < L) (i : Group) (q : Bool × Slot) (s : ℝ) :
    let lab := stationBatteryApparatus (ι := ι) x D key hL
    let W := stationCopyBattery lab L 0 s
    let level := stationLevelIndicator (ι := ι) x D key hL i q
    pullOp W level = level := by
  intro lab W level
  have hComm : Commute (unitaryOp W) level := by
    apply onTotal (stationJoint_total lab.split)
    rintro ⟨v,p⟩
    let z := lab.split.pair v (stationEquipmentBasis ι Key Group Slot p)
    change W (level z) = level (W z)
    have hWait : W z = _ :=
      StationBatteryExchange.equipmentWait (D := D) (key := key) (hL := hL) s 0 v p
    have hLevel : level z = _ := stationLevelIndicator_basis x D key hL i q v p
    rw [hLevel, hWait, map_smul, hLevel]
    split
    · exact hWait
    · simp
  apply ContinuousLinearMap.ext
  intro z
  change W.symm (level (W z)) = level z
  exact W.symm_apply_eq.mpr (DFunLike.congr_fun hComm.eq z).symm

theorem StationSharpRows.writerApart
    {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
      {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H} {S : History → Tangent}
      {N : ℕ} {k : Scale N} {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
      {T : PilotPlan w P N L C} {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
      {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    let σ := (W β).σ
    let h := (W β).h
    let V := fun i => stationDateReturn sh sectors basis hx B.writeLab S (P.z β.val) B.scale
      (2*σ) (W β).T (groupAt k i none)
    let G := fun i => stationOrdinaryCommand B.writeLab L 0 (2*σ) h (B.writeExchange i).cut
      (fun t => (V i t).identify) True
    let H := fun i s => stationWaitedCut B.J₀ (V i (2*σ+s)) (B.writeExchange i).cut L 0 (2*σ+s)
    let Q := fun i => B.J₀.left.pull (stationLevelIndicator (ι := k.Ports) x B.writer
      (stationWriterFlagKey k) B.scale i (true,()))
    let F := fun i s => B.J₀.left.pull (G i s)
    ∀ i j, i ≠ j → ∀ s,
      (∀ t, StationEquipmentApart B.R (F i s) (F j t)) ∧
      StationEquipmentApart B.R (F i s)
        (stationWaitedCut B.J₀ (B.writerReturn j) (B.writeExchange j).cut L 0 (2*σ)) ∧
      (∀ t (r : ℝ), StationEquipmentApart B.R (F i s) (r • H j t)) ∧
      (∀ r : ℝ, StationEquipmentApart B.R (F i s) (r • Q j)) := by
  intro σ h V G H Q F i j hij s
  let lab := B.writeLab
  let wait (t : ℝ) := stationCopyBattery lab L 0 t
  let cut := fun i => (B.writeExchange i).cut
  have hk := stationWriterFlagKey_injective k
  have hCuts (t : ℝ) :
      StationEquipmentApart lab.split (pullOp (wait s) (cut i)) (pullOp (wait t) (cut j)) := by
    have h := (B.writeExchange i).apart (B.writeExchange j) hk hij
      (stationWriterGroups_disjoint k hij) (B.writer.nominal i) (B.writer.nominal j) s 0 t 0
    rw [(B.writeExchange i).program_nominal, (B.writeExchange j).program_nominal] at h
    exact h
  have hCommand {Q' : Op lab.H}
      (hApart : StationEquipmentApart lab.split (pullOp (wait s) (cut i)) Q') :
      StationEquipmentApart lab.split (G i s) Q' := by
    intro T hField hTest
    let E := stationEquipmentEntry lab.split T x.o x.o
    have hE : lab.split.right.pull E = T :=
      left_of_commute (swapLegs lab.split) x.o (Cutoffs.vacuumNorm x.D) T hField
    rw [← hE]
    apply stationOrdinaryCommand_commute_equipment lab L 0 (2*σ) h (cut i)
      (fun t => (V i t).identify) True s E (V i s).equipment
    rw [hE]
    exact hApart T hField hTest
  have hReturned (t : ℝ) (U : Unitary lab.H lab.H)
      (hU : ∀ E, pullOp U (lab.split.right.pull E) = lab.split.right.pull E) :
      StationEquipmentApart lab.split (G i s) (pullOp (wait t) (pullOp U (cut j))) := by
    apply hCommand
    intro T hField hTest
    apply hCuts t T hField
    intro E hE
    apply hTest E
    have hFix : pullOp U (unitaryOp (wait t)) = unitaryOp (wait t) := by
      change pullOp U (unitaryOp (stationCopyBattery lab L 0 t)) = _
      rw [stationCopyBattery_op, hU]
    have hSwap : (wait t).trans U = U.trans (wait t) := by
      ext z
      change U (wait t z) = wait t (U z)
      exact (U.symm_apply_eq.mp (DFunLike.congr_fun hFix z)).symm
    have hPull (U₁ U₂ : Unitary lab.H lab.H) :
        pullOp (U₁.trans U₂) (cut j) = pullOp U₁ (pullOp U₂ (cut j)) :=
      ContinuousLinearMap.ext fun _ => rfl
    have hLift := stationPull_commute U hE
    rw [hU, ← hPull, ← hSwap, hPull] at hLift
    exact hLift
  have hSmul {A' Q' : Op Y} (hApart : StationEquipmentApart B.R A' Q') (r : ℝ) :
      StationEquipmentApart B.R A' (r • Q') := by
    intro T hField hTest
    exact hApart T hField (fun E hE => hTest E (hE.smul_left r))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    apply StationEquipmentApart.idle _ x.o (Cutoffs.vacuumNorm x.D) B.J₀ B.R B.field₀
    exact StationEquipmentApart.command lab L 0 (2*σ) 0 (2*σ) h h (cut i) (cut j)
      (fun t => (V i t).identify) (fun t => (V j t).identify) True True s t
      (V i s).equipment (V j t).equipment (hCuts t)
  · exact (hReturned (2*σ) (B.writerReturn j).identify (B.writerReturn j).equipment).idle
      x.o (Cutoffs.vacuumNorm x.D) B.J₀ B.R B.field₀
  · intro t r
    exact hSmul ((hReturned (2*σ+t) (V j (2*σ+t)).identify (V j (2*σ+t)).equipment).idle
      x.o (Cutoffs.vacuumNorm x.D) B.J₀ B.R B.field₀) r
  · intro r
    have hLevel := (stationBatteryFlag_preserved (B.writeExchange i) hk (B.writer.nominal i)
      B.writer.nominal (cut i) (by simp [cut]) j hij.symm).1
    rw [stationIncomingIndicator_eq, show B.writer.nominal j = () from Subsingleton.elim _ _]
      at hLevel
    have hWaitedLevel := stationPull_commute (wait s) hLevel
    rw [stationAppliedWriterApart_waitLevel (ι := k.Ports) x B.writer
      (stationWriterFlagKey k) B.scale j (true,()) s] at hWaitedLevel
    let E : Op lab.equipment := (stationBatteryFlagSplit (stationWriterFlagKey k) j).left.pull
      (StationFlags.pointer (ket (true,())))
    have hGLevel : Commute (G i s) (lab.split.right.pull E) :=
      stationOrdinaryCommand_commute_equipment lab L 0 (2*σ) h (cut i)
        (fun t => (V i t).identify) True s E (V i s).equipment hWaitedLevel
    exact hSmul ((stationAppliedWriterApart_right lab hGLevel).idle
      x.o (Cutoffs.vacuumNorm x.D) B.J₀ B.R B.field₀) r

end QG.Scalar.Measurements.Stations
