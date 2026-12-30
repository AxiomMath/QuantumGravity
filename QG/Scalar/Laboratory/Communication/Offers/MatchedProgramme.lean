import QG.Scalar.Laboratory.Communication.Offers.ProgrammeTransport
import QG.Scalar.Laboratory.Communication.Offers.ScaledList
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterGraph

/-! The physical, intermediate and ordinary rows use the same entry of
the finite programme, with one occupation map on all three column families. -/

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing QG.Scalar.Laboratory StageLayout OccupationSeries
open private mainMeter trialTest standbyMeter pairedMeter memoryMeter recordMeter
  from QG.Scalar.Laboratory.Communication.Offers.ProgrammeList

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n j : ℕ}

structure MatchedProgramme (E₀ : Equipment w₀ 1 n) (E : Equipment w (physicalS j) n)
    (A' : OscFrame w (StageIndex n)) (G : Unitary x.H x.H) (Q : Op x.H) where
  pilot : Pilot (StageIndex n)
  occupations : (StageIndex n → ℕ) → StageIndex n → ℕ
  weight : WeightControlled occupations
  physicalDials : Dials E.modes pilot
  intermediateDials : Dials A' pilot
  physical : MeterWriter x.H
  intermediate : MeterWriter x.H
  ordinary : MeterWriter x.H
  physical_joint : physical.meter = physicalDials.joint
  intermediate_joint : intermediate.meter = intermediateDials.joint
  physical_tag : physical.tag = ordinary.tag
  intermediate_tag : intermediate.tag = ordinary.tag
  ordinary_axes : ∀ i U, MeasurableSet U →
    ordinary.meter.P {y | y i ∈ U} = (w₀.freeΦ (E₀.modes.q (pilot i))).P U
  physical_write : ∀ a u, physical.write (E.modes.V a u) = E.modes.V (occupations a) u
  intermediate_write : ∀ a u, intermediate.write (A'.V a u) = A'.V (occupations a) u
  ordinary_write : ∀ a u, ordinary.write (E₀.D.V a u) = E₀.D.V (occupations a) u
  intermediateRow : Op x.H
  physical_match : MatchedRows physical intermediate n (physicalS j) (carry G Q) intermediateRow
  ordinary_match : MatchedRows intermediate ordinary n (physicalS j) intermediateRow
    (pullOp (E₀.B.scaling (physicalS j)) Q)

variable (E₀ : Equipment w₀ 1 n) (E : Equipment w (physicalS j) n)
    (A' : OscFrame w (StageIndex n)) {G : Unitary x.H x.H} (hG : LabWorkingGauge E.modes G)
    (hDials : ∀ P, Nonempty (Dials A' P))

include hG hDials

private theorem matchedProgramme_for_meter {P : Pilot (StageIndex n)}
    (M₀ : LabJointPilotMeters E₀.modes P) (M : LabJointPilotMeters E.modes P)
    (tag : ℤ) (f : (StageIndex n → ℕ) → StageIndex n → ℕ) (hf : WeightControlled f)
    (writer : Columns x.H (StageIndex n → ℕ) → Iso x.H x.H)
    (hAction : ∀ (D : Columns x.H (StageIndex n → ℕ)) a u, writer D (D.V a u) = D.V (f a) u)
    (hScale : carry (E₀.B.scaling (physicalS j)) (writer E₀.D.toColumns).toContinuousLinearMap =
      (writer E.D.toColumns).toContinuousLinearMap)
    {Q : Op x.H} (hQ : Q ∈ (MeterWriter.mk M.ordinary tag (writer E.D.toColumns)).rows n (physicalS j)) :
    Nonempty (MatchedProgramme E₀ E A' G Q) := by
  obtain ⟨M'⟩ := hDials P
  let A : MeterWriter x.H := ⟨M.ordinary, tag, writer E.D.toColumns⟩
  let T : MeterWriter x.H := ⟨M.physical.joint, tag, writer E.modes.toColumns⟩
  let T' : MeterWriter x.H := ⟨M'.joint, tag, writer A'.toColumns⟩
  let T₀ : MeterWriter x.H := ⟨M₀.ordinary, tag, writer E₀.D.toColumns⟩
  have hGM : Transported A.meter T.meter G :=
    WorkingTransport.meter_transport hG M.ordinary M.physical M.ordinary_axes
  have hUM : Transported T₀.meter A.meter (E₀.B.scaling (physicalS j)) :=
    ScaledRows.stageMeter_transport E₀ E M₀ M
  have hGW : carry G A.write.toContinuousLinearMap = T.write.toContinuousLinearMap :=
    WorkingTransport.writer_transport (D := E.D) hG f A.write T.write
      (hAction E.D.toColumns) (hAction E.modes.toColumns)
  obtain ⟨R, hPhysical, hOrdinary⟩ :=
    MeterWriter.exists_matchedRows (T' := T') hGM hUM rfl rfl hGW hScale hQ
  exact ⟨{
    pilot := P
    occupations := f
    weight := hf
    physicalDials := M.physical
    intermediateDials := M'
    physical := T
    intermediate := T'
    ordinary := T₀
    physical_joint := rfl
    intermediate_joint := rfl
    physical_tag := rfl
    intermediate_tag := rfl
    ordinary_axes := M₀.ordinary_axes
    physical_write := hAction E.modes.toColumns
    intermediate_write := hAction A'.toColumns
    ordinary_write := hAction E₀.D.toColumns
    intermediateRow := R
    physical_match := hPhysical
    ordinary_match := hOrdinary }⟩

/-- Every row of the ordinary programme has a matched physical and
intermediate row and a matched pullback to the original ordinary frame. -/
theorem Equipment.exists_matchedProgramme
    (hD : E.D = ScaledSpares.stageOrdinary E₀ E)
    {Q : Op x.H} (hQ : Q ∈ E.ordinaryRows) :
    Nonempty (MatchedProgramme E₀ E A' G Q) := by
  have press {P : Pilot (StageIndex n)} (M₀ : LabJointPilotMeters E₀.modes P)
      (M : LabJointPilotMeters E.modes P) (tag : ℤ) (I : Rails (StageIndex n))
      (hI : live I) (l : Lab.Letter)
      (h : Q ∈ (MeterWriter.mk M.ordinary tag (labPressedWriter E.D.toColumns I hI l)).rows
        n (physicalS j)) : Nonempty (MatchedProgramme E₀ E A' G Q) := by
    refine matchedProgramme_for_meter E₀ E A' hG hDials M₀ M tag (pressed I l)
      (pressed_weight I hI l) (fun D => labPressedWriter D I hI l)
      (fun D => labPressedWriter_apply D I hI l) ?_ h
    rw [hD]
    exact (ScaledRows.pressedWriter_carry E₀.B (physicalS j) E₀.D.toColumns I hI l).symm
  have record {P : Pilot (StageIndex n)} (M₀ : LabJointPilotMeters E₀.modes P)
      (M : LabJointPilotMeters E.modes P) (tag : ℤ) (W : Writers (StageIndex n))
      (last : Bool) (hW : Function.Injective (Function.uncurry (W last))) (l : Flag)
      (h : Q ∈ (MeterWriter.mk M.ordinary tag (labRecordWriter E.D.toColumns W last hW l)).rows
        n (physicalS j)) : Nonempty (MatchedProgramme E₀ E A' G Q) := by
    refine matchedProgramme_for_meter E₀ E A' hG hDials M₀ M tag (loadRecord W last l)
      (loadRecord_weight W last hW l) (fun D => labRecordWriter D W last hW l)
      (fun D => labRecordWriter_apply D W last hW l) ?_ h
    rw [hD]
    exact (ScaledRows.recordWriter_carry E₀.B (physicalS j) E₀.D.toColumns W last hW l).symm
  obtain ⟨M, hM, hRow⟩ := mem_iUnion₂.mp hQ
  rcases hM with ((((hMain | hStandby) | hPaired) | hMemory) | hRecord)
  · obtain ⟨⟨s, l⟩, rfl⟩ := hMain
    exact press (E₀.source s) (E.source s) (mainTag s) (origin s) (Equipment.origin_live s) l hRow
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hStandby
    exact press (E₀.trialMeter (j := 0) z direct) (E.trialMeter z direct) (extraTag z (some direct))
      (station (if direct then 1 else 0)) (station_live _) l hRow
  · obtain ⟨⟨z, direct, l⟩, rfl⟩ := hPaired
    exact press (E₀.trialMeter (j := 0) z direct) (E.trialMeter z direct) (extraTag z (some direct))
      (if direct then port (z.site.trial == .sender) .entry else side (z.site.trial == .sender))
      (by cases direct <;> exact rail_live _) l hRow
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hMemory
    exact press (E₀.trialMeter (j := 0) z true) (E.trialMeter z true) (extraTag z (some true))
      (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l hRow
  · obtain ⟨⟨z, last, l⟩, rfl⟩ := hRecord
    let sender := z.site.trial == .sender
    have hW : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
      fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
    exact record (E₀.trialMeter (j := 0) z true) (E.trialMeter z true) (extraTag z (some true))
      (writers sender) last hW l hRow

end QG.Scalar.Measurements.Laboratory
