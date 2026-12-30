import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEarlyTerminal

/-! Mount original fixed-stage early contacts in the timed signed
family without changing any contact selected on its cofinal tail. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Live Exit)
open QG.Canonical.PartnerPorts
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

set_option autoImplicit false

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {A q : ℝ} {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  (S : SignedTail.{u} B A q gap δ hmesh ready)

/-- The actual fixed-stage contacts on the finite prefix of the timed
family. Each contact includes the literal six-pair layout, original
entrance and first-arrival proof with the corrected exterior gate. -/
structure FixedStageEarlyContacts (k : ℕ) (D : StageDesign := S.design k) where
  layout : ∀ l : Live B, l.val.1 < S.tail.floor → LivePartnerLayout B.clock.s l.val
  contact : ∀ (l : Live B) (hl : l.val.1 < S.tail.floor),
    RoundedContact B l (layout l hl) k D
  subweight : ∀ (l : Live B), l.val.1 < S.tail.floor →
    (1/2 : ℝ) ≤ B.clock.s.ζ l.val.1 * r l.val.1

variable {S} {k : ℕ} {D : StageDesign} (P : FixedStageEarlyContacts S k D)

include P in
private theorem FixedStageEarlyContacts.sameDyad_inj {l m : Live B}
    (hl : l.val.1 < S.tail.floor) (hj : l.val.1 = m.val.1)
    (h : partnerSettingCode B.clock.s l.val = partnerSettingCode B.clock.s m.val) : l = m :=
  Subtype.ext (partnerSettingCode_injective l.property m.property hj (hmesh.2.2 l.val.1).1
    (P.subweight l hl) h)

include P in
/-- The original early key type is finite by injection into the
finite dyads and their actual six-digit code spaces. -/
theorem FixedStageEarlyContacts.finite :
    Finite {l : Live B // l.val.1 < S.tail.floor} := by
  let Code := Σ j : Fin S.tail.floor, Fin (codeBase (j.val, 0, 0) ^ 6)
  let encode (l : {l : Live B // l.val.1 < S.tail.floor}) : Code :=
    ⟨⟨l.val.val.1, l.property⟩, ⟨partnerSettingCode B.clock.s l.val.val,
      (P.layout l.val l.property).codeBound⟩⟩
  apply Finite.of_injective encode
  intro l m h
  exact Subtype.ext (P.sameDyad_inj l.property
    (congrArg (fun z : Code => z.1.val) h) (congrArg (fun z : Code => z.2.val) h))

/-- Install the same contacts and six-pair code. Across the join to
the tail the dyads differ, so the top-band separation is automatic. -/
def FixedStageEarlyContacts.defaults : EarlyRoundedDefaults S.tail where
  atKey l hl := (P.contact l hl).inputs
  codes := fun {l m} hl hm hne =>
    let C := P.contact l hl
    let D := P.contact m hm
    LivePartnerLayout.distinct C.inputs.ports D.inputs.ports (P.layout l hl) (P.layout m hm)
      (openingPorts_layout (P.layout l hl) C.price) (openingPorts_layout (P.layout m hm) D.price)
      (fun h he => hne (P.sameDyad_inj hl h he))
  mixed := fun {l m} hl hm =>
    let C := P.contact l hl
    let D := (S.tail.select m hm).val
    let L := P.layout l hl
    let L' := S.tail.layout m hm
    have hne : l.val.1 ≠ m.val.1 := (hl.trans_le hm).ne
    (LivePartnerLayout.distinct C.inputs.ports D.inputs.ports L L'
      (openingPorts_layout L C.price) (openingPorts_layout L' D.price)
      (fun h => (hne h).elim)).topBand hne
  size := ⟨partnerPortWindowConstant 6, fun _ _ => ⟨le_rfl, rfl⟩⟩

/-- The table keeps the exact early input, including its chosen
cutoff and corrected exterior data. -/
theorem FixedStageEarlyContacts.family_input_early {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor) (l : Live B)
    (hl : l.val.1 < S.tail.floor) :
    (S.family P.defaults charts copy hfloor).atKey l = (P.contact l hl).inputs :=
  S.tail.family_atKey_early P.defaults charts copy hfloor l hl

/-- The early opening uses exactly the physical first-arrival cutoff
plus the existing drain. Its slot period is the original stage period. -/
theorem FixedStageEarlyContacts.family_slots_early {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor) (l : Live B)
    (hl : l.val.1 < S.tail.floor) :
    let O := (S.family P.defaults charts copy hfloor).table.atKey l
    O.noSlots = (P.contact l hl).terminal.cutoff + terminalExtraSlots (r l.val.1) ∧
      O.d = D.mesh (P.layout l hl) k := by
  change
    let O := opening charts copy (late charts hfloor l) ((S.family P.defaults charts copy hfloor).atKey l)
    O.noSlots = _ ∧ O.d = _
  rw [P.family_input_early charts copy hfloor l hl]
  exact ⟨rfl, rfl⟩

/-- The last indexed early date fits the time aperture obtained by
multiplying the cubic slot count by this opening's own positive period. -/
theorem FixedStageEarlyContacts.family_slot_date_le {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor) (l : Live B)
    (hl : l.val.1 < S.tail.floor) :
    let O := (S.family P.defaults charts copy hfloor).table.atKey l
    (O.noSlots : ℝ) * period O.d ≤ ((⌊r l.val.1 ^ 3⌋₊ + 1 : ℕ) : ℝ) * period O.d := by
  let O := (S.family P.defaults charts copy hfloor).table.atKey l
  obtain ⟨hs, _⟩ := P.family_slots_early charts copy hfloor l hl
  change (O.noSlots : ℝ) * period O.d ≤ _
  rw [hs]
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (P.contact l hl).dated_slots)
  have hM : 0 ≤ l.val.2.1 := by
    have hR : 0 ≤ r l.val.1 := by unfold r; positivity
    linarith only [l.property.2.1.1, hR]
  have hε := O.d.allowed.2.2.2.2.2.1.1
  exact mul_nonneg (mul_nonneg (by linarith) hM) (sq_nonneg _)

/-- Use the actual terminal certificate to pay the cubic slots. The
single explicit main-line bound gives the strict frequency gap. -/
theorem FixedStageEarlyContacts.datedExitReady
    (hMain : ∀ (l : Live B) (hl : l.val.1 < S.tail.floor),
      20 * (P.contact l hl).terminal.K * ((k : ℝ) + 2) ≤ l.val.2.1) :
    P.defaults.DatedExitReady :=
  fun l hl => ⟨(P.contact l hl).terminal.dated_band_gap (hMain l hl),
    (P.contact l hl).dated_slots⟩

/-- The original stage-zero contacts need no additional date or slot
inequalities for the canonical dated exit. -/
theorem FixedStageEarlyContacts.datedExitReady_stage_zero (P : FixedStageEarlyContacts S 0 D) :
    P.defaults.DatedExitReady :=
  fun l hl => ⟨(P.contact l hl).dated_band_gap_stage_zero, (P.contact l hl).dated_slots⟩

/-- On a too-small live early dyad the existing canonical default
type is empty, by its own terminal requirement. -/
theorem EarlyRoundedDefaults.empty_of_log_radius_lt
    {l : Live B} (hl : l.val.1 < S.tail.floor) (hsmall : Real.log (r l.val.1) < 625) :
    IsEmpty (EarlyRoundedDefaults S.tail) :=
  ⟨fun P => (inputs_empty_of_log_radius_lt hsmall).false (P.atKey l hl)⟩

end QG.Scalar.Microscopic.PhysicalStationaryOpening
