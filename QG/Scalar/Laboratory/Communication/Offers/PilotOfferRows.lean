import QG.Scalar.Laboratory.Communication.Offers.PilotOffer
import QG.Scalar.Laboratory.Communication.Offers.PilotWriter
import QG.Scalar.Laboratory.Communication.Offers.OfferDates

/-! The actual guarded main and supplementary offers on one installed stage. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private PilotOffer.of_writer from QG.Scalar.Laboratory.Communication.Offers.PilotOffer
open private StagePlacement.origin_rail from QG.Scalar.Laboratory.Communication.Offers.StagePlacement
open private rail_not_pilot writer_not_pilot from QG.Scalar.Laboratory.Communication.Offers.PilotAddresses
open private StageLighting.cell_pos StageLighting.trialMeans_at StageLighting.trialSwitch
  from QG.Scalar.Laboratory.Communication.Offers.StageLighting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 300000
set_option maxRecDepth 1500

variable {c : Constants} {x : Realized c} {w : Field x} {n j : ℕ}

private theorem allZero_vacant {A : OscFrame w (StageIndex n)} (D : Ordinary A)
    {v : x.H.E} (hv : v ∈ Set.range (D.V 0)) (i : StageIndex n) :
    v ∈ zeroOccupation D.toColumns i := by
  obtain ⟨u, rfl⟩ := hv
  exact column_mem_zeroOccupation D.toColumns (a := 0) rfl u

private theorem pilot_off_rail (r : StageRail n) :
    ∀ i ∈ StageLayout.pilotModes n, i ∉ Set.range (Function.uncurry (StageLayout.rail r)) := by
  intro i hi
  rintro ⟨⟨s, b⟩, rfl⟩
  exact rail_not_pilot r s b hi

/-- The ordinary main comparator at the actual guarded physical date. -/
theorem Equipment.compared_pilotOffer {S : ℝ} (E : Equipment w S n)
    (install : Program → State x.H) (s : Program) {t : ℝ}
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) :
    let Q := E.compared install s t
    PilotOffer E.D (PresetTable.means E install (.inl s)) S t s.accept Q.write Q.row := by
  let Q := E.compared install s t
  let y := PresetTable.means E install (.inl s)
  let J := (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose
  have hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J :=
    (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose_spec
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) : y i (t / S) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inl s) hi) (t / S)
  have hRails : ∀ i ∈ StageLayout.pilotModes n,
      i ∉ Set.range (Function.uncurry (E.opening install s t).input) := by
    change ∀ i ∈ StageLayout.pilotModes n,
      i ∉ Set.range (Function.uncurry (StageLayout.origin s))
    obtain ⟨r, hr, _⟩ := StagePlacement.origin_rail (n := n) s
    rw [hr]
    exact pilot_off_rail r
  obtain ⟨hDate, hEnd⟩ := main_offer_dates s E.hS E.hn ht
  have hNormDate : t / S ∈ Set.Icc (-1 : ℝ) 4 := by
    exact ⟨(le_div_iff₀ E.hS).mpr (by simpa only [neg_mul, one_mul] using hDate.1),
      (div_le_iff₀ E.hS).mpr (hDate.2.trans hEnd)⟩
  obtain ⟨_, _, _, _, _, hMean⟩ := (E.geometry install s).2.2.2.2
  have hTime : S * (t / S) = t := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ E.hS.ne']
  have hCenter (i : Fin 10) :
      y (StageLayout.inputPilot s i) (t / S) =
        gain n * targetRow S (QG.Scalar.Laboratory.mainTag s) (fun _ => if s.accept then 1 else 0) t i := by
    have h := ((hMean (t / S) hNormDate).2.2 i).1
    change y (StageLayout.inputPilot s i) (t / S) =
      gain n * targetRow S (QG.Scalar.Laboratory.mainTag s) (QG.Scalar.Laboratory.mainSourceSwitch s S n) (S * (t / S)) i at h
    rw [hTime] at h
    simpa only [targetRow, StageLighting.source_switch_at_offer E.hn E.hS s t ht] using h
  change PilotOffer E.D y S t s.accept Q.write Q.row
  refine PilotOffer.of_writer E.D y S t s.accept Q.write Q.row
    (fun l => pressed (E.opening install s t).input l 0)
    (fun l u => Q.doubles l 0 u)
    (fun l i hi => QG.Scalar.Laboratory.labPressed_apply_off_rails _ l 0 (hRails i hi))
    (fun l => compared_write_commute_datedPilot Q J hJ (fun i u => y i (u / S)) hOff hRails l) ?_
  intro l f v hv
  exact compared_datedPilot_row_error (v := v) (y := fun i u => y i (u / S)) Q
    ((by decide : 2 ≤ 4).trans E.hn) s.accept hCenter
    (fun i => allZero_vacant E.D hv (StageLayout.inputPilot s i)) l f


variable {z : Check} {direct : Bool} {ρ : State x.H} {t : ℝ}

private theorem trial_pilot_center {E : Equipment w (physicalS j) n}
    (install : Program → State x.H) (_hAlt : z.alternative direct)
    (_ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) (i : Fin 10) :
    PresetTable.means E install (.inr z) (((E.trialGrid (j := j) z).entrance direct).entry i) (t / (physicalS j)) =
      gain n * targetRow (physicalS j) ((E.trialGrid (j := j) z).entrance direct).tag
        (fun _ => if z.site.accept then 1 else 0) t i := by
  have hSwitch : StageLighting.entrySwitch z (physicalS j) n direct t = if z.site.accept then 1 else 0 := by
    have h := (QG.Scalar.Laboratory.pilotSwitch_valid z.site.accept (z.whenOffered (physicalS j) n direct)
      (StageLighting.cell_pos E.hn E.hS)).2 t
    cases hs : z.site.accept
    · exact h.2.2 (Or.inl hs)
    · exact h.2.1 hs _ht
  have hEntry : ((E.trialGrid (j := j) z).entrance direct).entry i =
      StageLayout.trialAddress E.hn z (some direct, i) := rfl
  have hTag : ((E.trialGrid (j := j) z).entrance direct).tag = QG.Scalar.Laboratory.extraTag z (some direct) := rfl
  have hTime : (physicalS j) * (t / (physicalS j)) = t := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ E.hS.ne']
  have h := StageLighting.trialMeans_at E.hn z (physicalS j) (t / (physicalS j)) (some direct) i _hAlt
  rw [hTime] at h
  rw [hEntry, hTag]
  change StageLighting.trialMeans E.hn z (physicalS j) (StageLayout.trialAddress E.hn z (some direct, i))
    (t / (physicalS j)) = _
  simpa only [StageLighting.trialSwitch, targetRow, hSwitch] using h

private theorem trial_pilotOffer_of_writer {A : OscFrame w (StageIndex n)} {D : Ordinary A}
    {P : Pilot (StageIndex n)} {W : Dials A P} {S : ℝ} {tag : ℤ}
    {β : Type} [Fintype β] {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    {fresh : Fresh A press} (Q : ComparedTrial D fresh W n S tag t)
    (y : Means (StageIndex n)) (enabled : Bool) (hn : 2 ≤ n)
    (hCenter : ∀ i : Fin 10, y (P i) (t / S) =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (hFixed : ∀ l i, i ∈ StageLayout.pilotModes n → press l 0 i = 0)
    (hCommute : ∀ l, Commute (Q.write l).toContinuousLinearMap
      (unitaryOp (x.F.D (datedPilotLabel A y (t / S))))) :
    PilotOffer D y S t enabled Q.write Q.row := by
  refine PilotOffer.of_writer D y S t enabled Q.write Q.row
    (fun l => press l 0) (fun l u => Q.doubles l 0 u) hFixed hCommute ?_
  intro l f v hv
  exact comparedTrial_datedPilot_row_error (v := v) (y := fun i u => y i (u / S)) Q
    hn enabled hCenter (fun i => allZero_vacant D hv (P i)) l f

private theorem trial_pilotOffer_pressed_row {A : OscFrame w (StageIndex n)} {D : Ordinary A}
    {P : Pilot (StageIndex n)} {W : Dials A P} {S : ℝ} {tag : ℤ} {I : Rails (StageIndex n)}
    {fresh : Fresh A (pressed I)} (Q : ComparedTrial D fresh W n S tag t)
    (y : Means (StageIndex n)) (enabled : Bool) (hn : 2 ≤ n)
    (hCenter : ∀ i : Fin 10, y (P i) (t / S) =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i (t / S) = 0)
    (hI : ∀ i ∈ StageLayout.pilotModes n, i ∉ Set.range (Function.uncurry I)) :
    PilotOffer D y S t enabled Q.write Q.row :=
  trial_pilotOffer_of_writer Q y enabled hn hCenter
    (fun l i hi => QG.Scalar.Laboratory.labPressed_apply_off_rails I l 0 (hI i hi))
    (comparedTrial_pressed_write_commute_datedPilot I Q J hJ (fun i u => y i (u / S)) hOff hI)

private theorem trial_pilotOffer_record_row {A : OscFrame w (StageIndex n)} {D : Ordinary A}
    {P : Pilot (StageIndex n)} {W : Dials A P} {S : ℝ} {tag : ℤ}
    {R : Writers (StageIndex n)} {last : Bool} {fresh : Fresh A (loadRecord R last)}
    (Q : ComparedTrial D fresh W n S tag t) (y : Means (StageIndex n)) (enabled : Bool) (hn : 2 ≤ n)
    (hCenter : ∀ i : Fin 10, y (P i) (t / S) =
      gain n * targetRow S tag (fun _ => if enabled then 1 else 0) t i)
    (J : Unitary x.H x.H) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (hOff : ∀ i ∉ StageLayout.pilotModes n, y i (t / S) = 0)
    (hR : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last) :
    PilotOffer D y S t enabled Q.write Q.row := by
  refine trial_pilotOffer_of_writer (press := loadRecord R last) Q y enabled hn hCenter ?_
    (comparedTrial_record_write_commute_datedPilot R last Q J hJ (fun i u => y i (u / S)) hOff hR)
  intro l i hi
  simp only [loadRecord, dite_eq_right (hR i hi), Pi.zero_apply]

private theorem trial_pilotOffer_pressed {E : Equipment w (physicalS j) n}
    {I : Rails (StageIndex n)}
    (o : TrialOffer (j := j) E z direct ρ t (pressed I)) (install : Program → State x.H)
    (_hAlt : z.alternative direct)
    (_ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n)
    (_hI : ∀ i ∈ StageLayout.pilotModes n, i ∉ Set.range (Function.uncurry I)) :
    PilotOffer E.D (PresetTable.means E install (.inr z)) (physicalS j) t
      z.site.accept o.compared.write o.compared.row := by
  let J := (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose
  have hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J :=
    (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose_spec
  let y := PresetTable.means E install (.inr z)
  have hCenter := trial_pilot_center (j := j) (E := E) install _hAlt _ht
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) : y i (t / physicalS j) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inr z) hi) (t / physicalS j)
  exact trial_pilotOffer_pressed_row (I := I) o.compared y z.site.accept
    ((by decide : 2 ≤ 4).trans E.hn) hCenter J hJ hOff _hI

/-- The actual standby trial offer at either selected guarded entrance. -/
theorem Equipment.standbyOffer_pilotOffer (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (z : Check) (direct : Bool) (ρ : State x.H) {t : ℝ} (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    let o := E.standbyOffer install z direct ρ t
    PilotOffer E.D (PresetTable.means E install (.inr z)) (physicalS j) t
      z.site.accept o.compared.write o.compared.row :=
  trial_pilotOffer_pressed (j := j) (E.standbyOffer install z direct ρ t) install hAlt ht (pilot_off_rail _)

/-- The actual paired trial offer at either selected guarded entrance. -/
theorem Equipment.pairedOffer_pilotOffer (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (z : Check) (direct : Bool) (ρ : State x.H) {t : ℝ} (hAlt : z.alternative direct)
    (ht : |t - z.whenOffered (physicalS j) n direct| ≤ 0.01 * cell (physicalS j) n) :
    let o := E.pairedOffer install z direct ρ t
    PilotOffer E.D (PresetTable.means E install (.inr z)) (physicalS j) t
      z.site.accept o.compared.write o.compared.row := by
  apply trial_pilotOffer_pressed (j := j) (E.pairedOffer install z direct ρ t) install hAlt ht
  cases direct <;> exact pilot_off_rail _

/-- The actual memory trial offer keeps all pilot coordinates vacant. -/
theorem Equipment.memoryOffer_pilotOffer (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (z : Check) (last : Bool) (ρ : State x.H) {t : ℝ}
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    let o := E.memoryOffer install z last ρ t
    PilotOffer E.D (PresetTable.means E install (.inr z)) (physicalS j) t
      z.site.accept o.compared.write o.compared.row :=
  trial_pilotOffer_pressed (j := j) (E.memoryOffer install z last ρ t) install (QG.Scalar.Laboratory.trialDirect_alternative z) ht
    (pilot_off_rail _)

/-- The actual record trial also retains the ready input as a record flag. -/
theorem Equipment.recordOffer_pilotOffer (E : Equipment w (physicalS j) n) (install : Program → State x.H)
    (z : Check) (last : Bool) (ρ : State x.H) {t : ℝ}
    (ht : |t - z.whenOffered (physicalS j) n true| ≤ 0.01 * cell (physicalS j) n) :
    let o := E.recordOffer install z last ρ t
    PilotOffer E.D (PresetTable.means E install (.inr z)) (physicalS j) t
      z.site.accept o.compared.write o.compared.row := by
  let o := E.recordOffer install z last ρ t
  let R := (E.apparatus install).write z.site
  let J := (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose
  have hJ : QG.Scalar.Laboratory.LabWorkingGauge E.modes J :=
    (QG.Scalar.Laboratory.labWorkingGauge_exists E.a E.B E.b E.hx E.modes).choose_spec
  have hR : ∀ i ∈ StageLayout.pilotModes n, i ∉ recordAddresses R last := by
    intro i hi
    rintro ⟨⟨b, k⟩, rfl⟩
    exact writer_not_pilot (z.site.trial == .sender) last b k hi
  have hCenter := trial_pilot_center (j := j) (E := E) install (QG.Scalar.Laboratory.trialDirect_alternative z) ht
  let y := PresetTable.means E install (.inr z)
  have hOff (i : StageIndex n) (hi : i ∉ StageLayout.pilotModes n) : y i (t / physicalS j) = 0 :=
    congrFun (PresetTable.means_eq_zero_off_pilots E install (.inr z) hi) (t / physicalS j)
  exact trial_pilotOffer_record_row (R := R) (last := last) o.compared y z.site.accept
    ((by decide : 2 ≤ 4).trans E.hn) hCenter J hJ hOff hR

end QG.Scalar.Measurements.Laboratory
