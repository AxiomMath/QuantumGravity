import QG.Scalar.Laboratory.Communication.Offers.ScaledRows

/-! Positive dilation carries the exact canonical list of ordinary rows. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledList

open ScalarModel ScalarModel.Lab Recognition Canonical.Timing QG.Scalar.Laboratory StageLayout
open private mainMeter trialTest standbyMeter pairedMeter memoryMeter recordMeter
  from QG.Scalar.Laboratory.Communication.Offers.ProgrammeList

private abbrev MeterIndex :=
  ((((Program × Lab.Letter) ⊕ (Check × Bool × Lab.Letter)) ⊕
    (Check × Bool × Lab.Letter)) ⊕ (Check × Bool × Lab.Letter)) ⊕ (Check × Bool × Flag)

variable {c : Constants} {x : Realized c} {w₀ w : Field x} {n j : ℕ}

private def meterAt (E : Equipment w (physicalS j) n) : MeterIndex → MeterWriter x.H :=
  Sum.elim
    (Sum.elim
      (Sum.elim
        (Sum.elim (fun p => mainMeter E p.1 p.2) (fun p => standbyMeter E p.1 p.2.1 p.2.2))
        (fun p => pairedMeter E p.1 p.2.1 p.2.2))
      (fun p => memoryMeter E p.1 p.2.1 p.2.2))
    (fun p => recordMeter E p.1 p.2.1 p.2.2)

private theorem rows_eq_iUnion (E : Equipment w (physicalS j) n) :
    E.ordinaryRows = ⋃ k, (meterAt E k).rows n (physicalS j) := by
  have hMeters : E.meters = range (meterAt E) := by
    simp only [Equipment.meters, meterAt, Set.Sum.elim_range]
  rw [Equipment.ordinaryRows, hMeters, biUnion_range]

variable (E₀ : Equipment w₀ (physicalS 0) n) (E : Equipment w (physicalS j) n)
  (hD : E.D = ScaledSpares.stageOrdinary E₀ E)

include hD in
private theorem meterAt_rows_scale (k : MeterIndex) :
    carry (E₀.B.scaling (physicalS j)) '' (meterAt (j := 0) E₀ k).rows n 1 =
      (meterAt E k).rows n (physicalS j) := by
  have press {P : Pilot (StageIndex n)} (M₀ : LabJointPilotMeters E₀.modes P)
      (M : LabJointPilotMeters E.modes P) (tag : ℤ) (I : Rails (StageIndex n))
      (hI : live I) (l : Lab.Letter) :
      carry (E₀.B.scaling (physicalS j)) '' (MeterWriter.mk M₀.ordinary tag
          (labPressedWriter E₀.D.toColumns I hI l)).rows n 1 =
        (MeterWriter.mk M.ordinary tag (labPressedWriter E.D.toColumns I hI l)).rows n (physicalS j) := by
    rw [hD]
    exact ScaledRows.stagePressed_rows_scale E₀ E M₀ M tag I hI l
  have record {P : Pilot (StageIndex n)} (M₀ : LabJointPilotMeters E₀.modes P)
      (M : LabJointPilotMeters E.modes P) (tag : ℤ) (W : Writers (StageIndex n))
      (last : Bool) (hW : Function.Injective (Function.uncurry (W last))) (l : Flag) :
      carry (E₀.B.scaling (physicalS j)) '' (MeterWriter.mk M₀.ordinary tag
          (labRecordWriter E₀.D.toColumns W last hW l)).rows n 1 =
        (MeterWriter.mk M.ordinary tag (labRecordWriter E.D.toColumns W last hW l)).rows n (physicalS j) := by
    rw [hD]
    exact ScaledRows.stageRecord_rows_scale E₀ E M₀ M tag W last hW l
  rcases k with ((((⟨s,l⟩ | ⟨z,d,l⟩) | ⟨z,d,l⟩) | ⟨z,last,l⟩) | ⟨z,last,l⟩)
  · exact press (E₀.source s) (E.source s) (mainTag s) (origin s) (Equipment.origin_live s) l
  · exact press (E₀.trialMeter (j := 0) z d) (E.trialMeter z d) (extraTag z (some d))
      (station (if d then 1 else 0)) (station_live _) l
  · exact press (E₀.trialMeter (j := 0) z d) (E.trialMeter z d) (extraTag z (some d))
      (if d then port (z.site.trial == .sender) .entry else side (z.site.trial == .sender))
      (by cases d <;> exact rail_live _) l
  · exact press (E₀.trialMeter (j := 0) z true) (E.trialMeter z true) (extraTag z (some true))
      (port (z.site.trial == .sender) (if last then .second else .first)) (rail_live _) l
  · let sender := z.site.trial == .sender
    have hW : Function.Injective (Function.uncurry (writers (n := n) sender last)) :=
      fun a b he => congrArg Prod.snd (writers_injective sender (a₁ := (last, a)) (a₂ := (last, b)) he)
    exact record (E₀.trialMeter (j := 0) z true) (E.trialMeter z true) (extraTag z (some true))
      (writers sender) last hW l

include hD in
theorem ordinaryRows_scale :
    carry (E₀.B.scaling (physicalS j)) '' (Equipment.ordinaryRows (j := 0) E₀) = E.ordinaryRows := by
  rw [rows_eq_iUnion E₀, rows_eq_iUnion E, image_iUnion]
  exact iUnion_congr (meterAt_rows_scale E₀ E hD)

end QG.Scalar.Measurements.Laboratory.ScaledList
