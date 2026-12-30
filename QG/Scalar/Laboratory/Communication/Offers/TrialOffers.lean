import QG.Scalar.Laboratory.Communication.Offers.Equipment
import QG.Scalar.Laboratory.Controls.LabFreshCalibration

/-! Supplementary offers on the installed entrance meters, using the
actual trial stock at the offer date. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Witness Recognition Canonical.Timing

variable {c : Constants} {x : Realized c} {w : Field x} {j n : ℕ}

namespace Equipment

variable (E : Equipment w (physicalS j) n)

def trialGrid (z : Check) : TrialGrid E.modes :=
  StageLighting.measuredTrialGrid (S := physicalS j) E.hn E.a E.B E.b E.hx z

def trialMeter (z : Check) (direct : Bool) :
    QG.Scalar.Laboratory.LabJointPilotMeters E.modes ((E.trialGrid z).entrance direct).entry :=
  StageLighting.pilotMeters E.a E.B E.b E.hx (StageLayout.trialEntranceCenter E.hn z direct) 0

theorem trialMeter_physical (z : Check) (direct : Bool) :
    (E.trialMeter z direct).physical = ((E.trialGrid z).entrance direct).dials := rfl

end Equipment

/-- The actual offer and its ordinary comparison use the same entrance
and the same opening angle, on the waited trial stock. -/
structure TrialOffer (E : Equipment w (physicalS j) n) (z : Check) (direct : Bool)
    (ρ : State x.H) (t : ℝ) {β : Type} [Fintype β]
    (press : β → (StageIndex n → ℕ) → StageIndex n → ℕ) where
  fresh : Fresh E.modes press
  compared : ComparedTrial E.D fresh ((E.trialGrid z).entrance direct).dials
    n (physicalS j) ((E.trialGrid z).entrance direct).tag t
  angle_eq : compared.angle = QG.Scalar.Laboratory.labOpeningAngle n (physicalS j) ((E.trialGrid z).entrance direct).tag t
  meter_eq : compared.meter = (E.trialMeter z direct).ordinary
  stock_eq : fresh.supply.stock = Witness.inFrame (x.wait ((t + physicalS j) * c.length)) ρ

theorem TrialOffer.stock_reduced {E : Equipment w (physicalS j) n} {z : Check} {direct : Bool}
    {ρ : State x.H} {t : ℝ} {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : TrialOffer E z direct ρ t press) :
    Reduced (waitMap x ((t + physicalS j) * c.length)) ρ o.fresh.supply.stock := by
  rw [o.stock_eq]
  exact Witness.pushed _ _

namespace Equipment

variable (E : Equipment w (physicalS j) n)

private def pressedTrialOffer (z : Check) (direct : Bool) (I : Rails (StageIndex n))
    (hI : live I) (ρ : State x.H) (t : ℝ) : TrialOffer E z direct ρ t (pressed I) := by
  let p := (E.trialGrid z).entrance direct
  let meter := E.trialMeter z direct
  let stock := Witness.inFrame (x.wait ((t + physicalS j) * c.length)) ρ
  let fresh := QG.Scalar.Laboratory.labFreshAnglePressed E.J p.dials I hI stock n (physicalS j) p.tag t
  let compared : ComparedTrial E.D fresh p.dials n (physicalS j) p.tag t := {
    angle := QG.Scalar.Laboratory.labOpeningAngle n (physicalS j) p.tag t
    smooth := QG.Scalar.Laboratory.labOpeningAngle_smooth n (physicalS j) p.tag t
    decides := fun y => ⟨QG.Scalar.Laboratory.labOpeningAngle_range n (physicalS j) p.tag t y,
      QG.Scalar.Laboratory.labOpeningAngle_inner E.positive, QG.Scalar.Laboratory.labOpeningAngle_outer E.positive⟩
    accept := rfl
    reject := rfl
    meter := meter.ordinary
    axes := meter.ordinary_axes
    write := QG.Scalar.Laboratory.labPressedWriter E.D.toColumns I hI
    doubles := QG.Scalar.Laboratory.labPressedWriter_apply E.D.toColumns I hI
  }
  exact ⟨fresh, compared, rfl, rfl, rfl⟩

variable (install : Program → State x.H)

local notation "T" => E.apparatus install
local notation "S" => physicalS j

def standbyOffer (z : Check) (direct : Bool) (ρ : State x.H) (t : ℝ) :
    TrialOffer E z direct ρ t (pressed ((T).station (if direct then 1 else 0))) := by
  have hStation : (if direct then 1 else 0) ≤ n := by
    cases direct
    · exact Nat.zero_le n
    · exact E.positive
  exact E.pressedTrialOffer z direct _ ((E.addressed install).2.1 _ hStation).1 ρ t

def pairedOffer (z : Check) (direct : Bool) (ρ : State x.H) (t : ℝ) :
    TrialOffer E z direct ρ t
      (pressed (if direct then (T).rails z.site .entry else StageLayout.side (z.site.trial == .sender))) := by
  apply E.pressedTrialOffer z direct _ _ ρ t
  cases direct
  · exact StageLayout.rail_live (.inl (.inr (z.site.trial == .sender)))
  · exact ((E.addressed install).2.2 z.site |>.2.2.2.1 Use.entry).1

def memoryOffer (z : Check) (last : Bool) (ρ : State x.H) (t : ℝ) :
    TrialOffer E z true ρ t (pressed ((T).rails z.site (if last then .second else .first))) :=
  E.pressedTrialOffer z true _
    ((E.addressed install).2.2 z.site |>.2.2.2.1 (if last then .second else .first)).1 ρ t

private theorem trialRecord_injective (z : Check) (last : Bool) :
    Function.Injective (Function.uncurry ((T).write z.site last)) := by
  intro a b he
  have all := ((E.addressed install).2.2 z.site).2.2.2.2.1
  exact congrArg Prod.snd (all (a₁ := (last, a)) (a₂ := (last, b)) he)

private def trialRecordSplit (H : Hilbert) :
    Split H (Register (Option Flag)) (Witness.hasSplit H (Register (Option Flag))).choose :=
  Classical.choice (Witness.hasSplit H (Register (Option Flag))).choose_spec

def recordOffer (z : Check) (last : Bool) (ρ : State x.H) (t : ℝ) :
    TrialOffer E z true ρ t (loadRecord ((T).write z.site) last) := by
  let p := (E.trialGrid z).entrance true
  let meter := E.trialMeter z true
  let stock := Witness.inFrame (x.wait ((t + S) * c.length)) ρ
  let W := (T).write z.site
  have hW := E.trialRecord_injective install z last
  let fresh := QG.Scalar.Laboratory.labFreshAngleRecord (trialRecordSplit x.H) p.dials W last hW stock n S p.tag t
  let compared : ComparedTrial E.D fresh p.dials n S p.tag t := {
    angle := QG.Scalar.Laboratory.labOpeningAngle n S p.tag t
    smooth := QG.Scalar.Laboratory.labOpeningAngle_smooth n S p.tag t
    decides := fun y => ⟨QG.Scalar.Laboratory.labOpeningAngle_range n S p.tag t y,
      QG.Scalar.Laboratory.labOpeningAngle_inner E.positive, QG.Scalar.Laboratory.labOpeningAngle_outer E.positive⟩
    accept := rfl
    reject := rfl
    meter := meter.ordinary
    axes := meter.ordinary_axes
    write := QG.Scalar.Laboratory.labRecordWriter E.D.toColumns W last hW
    doubles := QG.Scalar.Laboratory.labRecordWriter_apply E.D.toColumns W last hW
  }
  exact ⟨fresh, compared, rfl, rfl, rfl⟩

theorem standbyOffer_localAt (z : Check) (hz : z.port = .standby)
    (direct : Bool) (ρ : State x.H) (t : ℝ) :
    let o := (E.standbyOffer install z direct ρ t).fresh
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre S n direct) (c.length * cell S n))) :=
  QG.Scalar.Laboratory.labTrialStandby_localAt T direct hz (E.addressed install)
    (E.trial_geometry install z).1 _ (E.standbyOffer install z direct ρ t).compared.control

theorem pairedOffer_localAt (z : Check) (hz : z.port = .paired)
    (direct : Bool) (ρ : State x.H) (t : ℝ) :
    let o := (E.pairedOffer install z direct ρ t).fresh
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre S n direct) (c.length * cell S n))) :=
  QG.Scalar.Laboratory.labTrialPaired_localAt T direct (StageLayout.side (z.site.trial == .sender)) hz (E.addressed install)
    (StagePlacement.paired_side_placement E.hd E.hn z hz).1
    (E.trial_geometry install z).1 _ (E.pairedOffer install z direct ρ t).compared.control

theorem memoryOffer_localAt (z : Check) (last : Bool) (hz : z.port = .memory last)
    (ρ : State x.H) (t : ℝ) :
    let o := (E.memoryOffer install z last ρ t).fresh
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) :=
  QG.Scalar.Laboratory.labTrialMemory_localAt T last hz (E.addressed install)
    (E.trial_geometry install z).1 _ (E.memoryOffer install z last ρ t).compared.control

theorem recordOffer_localAt (z : Check) (last : Bool) (hz : z.port = .record last)
    (ρ : State x.H) (t : ℝ) :
    let o := (E.recordOffer install z last ρ t).fresh
    o.supply.localAt o.split (supportedLabels x
      (Metric.ball (c.length • z.centre S n true) (c.length * cell S n))) :=
  QG.Scalar.Laboratory.labTrialRecord_localAt T last hz (E.addressed install)
    (E.trial_geometry install z).1 _ (E.recordOffer install z last ρ t).compared.control

end Equipment

end QG.Scalar.Measurements.Laboratory
