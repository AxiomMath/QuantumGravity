import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningPhysical
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryUpperResidence

/-! Cofinal assembly of the original rounded stationary openings. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PartnerPorts
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry)
open private meshReciprocal meshReciprocal_bounds from QG.Scalar.BlackHoles.Records.Histories.Mesh

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}

/-- The physical constants fixed at one stage, before selecting its
contact or specifying an occupied entrance. -/
structure StageDesign where
  C : ℝ
  A : ℝ
  C_gt_one : 1 < C
  C_price : (partnerPortGridPrice 1 6 : ℝ) ≤ C
  C_frame : Real.pi ^ 4 / 4 ≤ C
  A_large : 8 * Real.pi + 2 < A

/-- At a fixed stage the key still supplies its own rounded reserve. -/
def StageDesign.mesh (D : StageDesign) {S : Schedule} {s : IdleLaw.Setting}
    (L : LivePartnerLayout S s) (k : ℕ) : Mesh s :=
  stagedStationaryMesh L k D.C D.A D.C_gt_one D.C_price D.A_large

/-- A contact selected on the same rounded mesh and entrance used by
the physical opening. The terminal cutoff is the selected one. -/
structure RoundedContact (B : QG.Canonical.BH.System w f J F) (l : Live B)
    (L : LivePartnerLayout B.clock.s l.val) (k : ℕ) (D : StageDesign) where
  price : L.price = (D.mesh L k).partner
  ready : ReadyContact B (D.mesh L k) L price
  entrance : Entrance B (D.mesh L k)
  contact : StationaryContactData (D.mesh L k)
  decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix (D.mesh L k) (stationaryGates contact ready.allocation F) m ^ n‖) atTop (𝓝 0)
  terminal : Terminal B contact ready.allocation ready.exterior
  cutoff_le : terminal.cutoff ≤ entry (D.mesh L k) B + 1

/-- Package the original selected contact and its `N + 1` terminal.
The entrance and mixer from the menu test become the opening fields. -/
def RoundedContact.ofSelected {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    {k : ℕ} {D : StageDesign} {hp : L.price = (D.mesh L k).partner}
    (R : ReadyContact B (D.mesh L k) L hp) (U : Entrance B (D.mesh L k))
    (G : StationaryContactData (D.mesh L k))
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix (D.mesh L k) (stationaryGates G R.allocation F) m ^ n‖) atTop (𝓝 0))
    (T : Terminal B G R.allocation R.exterior) {N : ℕ}
    (hN : N + 1 ≤ entry (D.mesh L k) B) (hT : T.cutoff = N + 1) : RoundedContact B l L k D :=
  ⟨hp,R,U,G,decay,T,hT.le.trans (hN.trans (Nat.le_succ _))⟩

/-- Form the opening inputs directly from the selected contact. -/
def RoundedContact.inputs {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    {k : ℕ} {D : StageDesign} (E : RoundedContact B l L k D) : Inputs B l.val :=
  E.ready.selectedInputs E.entrance D.C_frame E.contact E.decay E.terminal

/-- The count exponent whose readiness is paid before choosing the
common stage. -/
def roundedCutoffExponent (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem roundedCutoffExponent_pos (k : ℕ) : 0 < roundedCutoffExponent k := by
  unfold roundedCutoffExponent
  positivity

private theorem eventually_roundedCutoffExponent_le {stage : ℕ → ℕ}
    (hstage : Tendsto stage atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, roundedCutoffExponent (stage j) ≤ ε := by
  obtain ⟨n,h⟩ := exists_nat_gt (1 / ε)
  filter_upwards [tendsto_atTop.mp hstage n] with j hj
  unfold roundedCutoffExponent
  have hcast : (n : ℝ) ≤ stage j := Nat.cast_le.mpr hj
  have hlt : 1 / ε ≤ (stage j : ℝ) + 1 := by linarith only [h,hcast]
  simpa using one_div_le_one_div_of_le (one_div_pos.mpr hε) hlt

variable (D : ℕ → StageDesign)
  (accept : ∀ (k : ℕ) (l : Live B) (L : LivePartnerLayout B.clock.s l.val),
    RoundedContact B l L k (D k) → Prop)

/-- The common stage and original rounded contacts on the ready tail.
The acceptance predicate keeps the supplier's occupied entrance and
menu certificate attached to the contact selected at each live key. -/
structure RoundedTail where
  floor : ℕ
  stage : ℕ → ℕ
  monotone : Monotone stage
  cofinal : Tendsto stage atTop atTop
  subpower : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, (stage j : ℝ) ≤ r j ^ ε
  layout : ∀ l : Live B, floor ≤ l.val.1 → LivePartnerLayout B.clock.s l.val
  select : ∀ (l : Live B) (hl : floor ≤ l.val.1),
    {E : RoundedContact B l (layout l hl) (stage l.val.1) (D (stage l.val.1)) //
      accept (stage l.val.1) l (layout l hl) E}
  injCode : ∀ j, floor ≤ j → Set.InjOn (partnerSettingCode B.clock.s) {s : IdleLaw.Setting |
    QG.Canonical.BH.IdleLaw.activeKey B s ∧ s.1 = j}
  cutoff : ∀ (l : Live B) (hl : floor ≤ l.val.1),
    (((entry ((D (stage l.val.1)).mesh (layout l hl) (stage l.val.1)) B) + 1 : ℕ) : ℝ) ≤
      r l.val.1 ^ (2 + roundedCutoffExponent (stage l.val.1))

/-- Diagonalize the original fixed-stage selection together with the
per-stage rounded entry growth. No uniform bound on the stage constants
is required. -/
theorem exists_roundedTail (hmesh : mesh B.clock.s)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∀ L : LivePartnerLayout B.clock.s l.val,
        Nonempty {E : RoundedContact B l L k (D k) // accept k l L E}) :
    Nonempty (RoundedTail D accept) := by
  let Ready (j k : ℕ) :=
    (∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
      Nonempty {E : RoundedContact B l L k (D k) // accept k l L E}) ∧
    ((∀ s : IdleLaw.Setting, QG.Canonical.BH.IdleLaw.activeKey B s → s.1 = j →
      Nonempty (LivePartnerLayout B.clock.s s)) ∧
      Set.InjOn (partnerSettingCode B.clock.s) {s : IdleLaw.Setting |
        QG.Canonical.BH.IdleLaw.activeKey B s ∧ s.1 = j}) ∧
    (∀ l : Live B, l.val.1 = j → ∀ L : LivePartnerLayout B.clock.s l.val,
      (((entry ((D k).mesh L k) B) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + roundedCutoffExponent k))
  have hReady (k : ℕ) : ∀ᶠ j in atTop, Ready j k := by
    have ha : 0 < meshReciprocal k / 2 := half_pos (meshReciprocal_bounds k).1
    filter_upwards [supply k, eventually_livePartnerLayouts hmesh,
      StationaryUpperResidence.eventually_entry_cutoff_growth x (B := B) (D k).C
        (meshReciprocal k / 2) ha (roundedCutoffExponent_pos k)] with j hs hl hc
    exact ⟨hs,hl,fun l h L => hc l h ((D k).mesh L k) le_rfl le_rfl⟩
  obtain ⟨stage,hmono,hcofinal,_,hsub,hready⟩ := exists_stationaryStages Ready hReady
  obtain ⟨floor,hfloor⟩ := eventually_atTop.mp hready
  let layout (l : Live B) (hl : floor ≤ l.val.1) : LivePartnerLayout B.clock.s l.val :=
    Classical.choice ((hfloor l.val.1 hl).2.1.1 l.val l.property rfl)
  exact ⟨⟨floor,stage,hmono,hcofinal,hsub,layout,
    fun l hl => Classical.choice ((hfloor l.val.1 hl).1 l rfl (layout l hl)),
    fun j hj => (hfloor j hj).2.1.2,
    fun l hl => (hfloor l.val.1 hl).2.2 l rfl (layout l hl)⟩⟩

/-- A single supplied rounded contact per live key suffices. All
layout fields certify the same rounded code and carry only proofs. -/
theorem exists_roundedTail_of_chosen (hmesh : mesh B.clock.s)
    (supply : ∀ k, ∀ᶠ j : ℕ in atTop, ∀ l : Live B, l.val.1 = j →
      ∃ L : LivePartnerLayout B.clock.s l.val,
        Nonempty {E : RoundedContact B l L k (D k) // accept k l L E}) :
    Nonempty (RoundedTail D accept) := by
  apply exists_roundedTail D accept hmesh
  intro k
  filter_upwards [supply k] with j hj l hl L
  obtain ⟨L',h⟩ := hj l hl
  have he : L' = L := by cases L'; cases L; rfl
  exact he ▸ h

variable {D accept}

/-- Read the exact input selected on the cofinal tail. -/
def RoundedTail.inputs (A : RoundedTail D accept) (l : Live B) (hl : A.floor ≤ l.val.1) :
    Inputs B l.val := (A.select l hl).val.inputs

theorem RoundedTail.inputs_mesh (A : RoundedTail D accept) (l : Live B) (hl : A.floor ≤ l.val.1) :
    (A.inputs l hl).d = (D (A.stage l.val.1)).mesh (A.layout l hl) (A.stage l.val.1) := rfl

private theorem RoundedTail.distinct (A : RoundedTail D accept) {l k : Live B}
    (hl : A.floor ≤ l.val.1) (hk : A.floor ≤ k.val.1) (hne : l ≠ k) :
    PartnerCode.Distinct (A.inputs l hl).ports (A.inputs k hk).ports := by
  exact LivePartnerLayout.distinct (A.inputs l hl).ports (A.inputs k hk).ports
    (A.layout l hl) (A.layout k hk)
    (openingPorts_layout (A.layout l hl) (A.select l hl).val.price)
    (openingPorts_layout (A.layout k hk) (A.select k hk).val.price)
    (fun h hc => hne (Subtype.ext (A.injCode l.val.1 hl ⟨l.property,rfl⟩ ⟨k.property,h.symm⟩ hc)))

private theorem partnerDistinct_symm {s t : IdleLaw.Setting} {d : Mesh s} {d' : Mesh t}
    {μ μ' : MeasureTheory.Measure Mat3} {P : PartnerFrame.Data s μ} {P' : PartnerFrame.Data t μ'}
    {a : PartnerPorts.Data x B.H F d P} {b : PartnerPorts.Data x B.H F d' P'}
    (hab : PartnerCode.Distinct a b) : PartnerCode.Distinct b a :=
  ⟨fun h => (hab.topBand (Ne.symm h)).symm, fun h => (hab.code h.symm).symm,
    fun h n => (hab.profiles h.symm n).symm⟩

/-- The finite prefix keeps its original chosen openings. The mixed
code condition only compares these defaults with the actual selected
tail, on different dyads. -/
structure EarlyRoundedDefaults (A : RoundedTail D accept) where
  atKey : ∀ l : Live B, l.val.1 < A.floor → Inputs B l.val
  codes : ∀ {l k : Live B} (hl : l.val.1 < A.floor) (hk : k.val.1 < A.floor), l ≠ k →
    PartnerCode.Distinct (atKey l hl).ports (atKey k hk).ports
  mixed : ∀ {l k : Live B} (hl : l.val.1 < A.floor) (hk : A.floor ≤ k.val.1),
    Disjoint (atKey l hl).ports.topBand (A.inputs k hk).ports.topBand
  size : ∃ C : ℝ, ∀ l hl, (atKey l hl).ports.C ≤ C ∧ (atKey l hl).ports.pairs = 6

private theorem EarlyRoundedDefaults.mixedDistinct {A : RoundedTail D accept}
    (P : EarlyRoundedDefaults A) {l k : Live B} (hl : l.val.1 < A.floor)
    (hk : A.floor ≤ k.val.1) : PartnerCode.Distinct (P.atKey l hl).ports (A.inputs k hk).ports :=
  ⟨fun _ => P.mixed hl hk, fun h => False.elim ((hl.trans_le hk).ne h),
    fun h _ => False.elim ((hl.trans_le hk).ne h)⟩

/-- A clock whose first live dyad lies in the chosen tail has no early
opening defaults to supply. -/
def EarlyRoundedDefaults.empty (A : RoundedTail D accept) (hfloor : A.floor ≤ B.clock.s.floor) :
    EarlyRoundedDefaults A where
  atKey l hl := False.elim (hl.not_ge (hfloor.trans l.property.1.1))
  codes := fun {l _} hl _ _ => False.elim (hl.not_ge (hfloor.trans l.property.1.1))
  mixed := fun {l _} hl _ => False.elim (hl.not_ge (hfloor.trans l.property.1.1))
  size := ⟨0,fun l hl => False.elim (hl.not_ge (hfloor.trans l.property.1.1))⟩

variable (A : RoundedTail D accept) (P : EarlyRoundedDefaults A)

private def roundedAtKey (l : Live B) : Inputs B l.val :=
  if hl : A.floor ≤ l.val.1 then A.inputs l hl else P.atKey l (Nat.lt_of_not_le hl)

private theorem roundedAtKey_late (l : Live B) (hl : A.floor ≤ l.val.1) :
    roundedAtKey A P l = A.inputs l hl := dite_eq_left hl

private theorem roundedAtKey_early (l : Live B) (hl : l.val.1 < A.floor) :
    roundedAtKey A P l = P.atKey l hl := dite_eq_right hl.not_ge

/-- Build the physical opening family on the one cofinal selection.
All asymptotic fields use the identical rounded input at each key. -/
def RoundedTail.family {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies)
    (copy : Fin copies) (hfloor : charts.floor ≤ B.clock.s.floor) : Family B where
  copies := copies
  charts := charts
  copy := copy
  floor := hfloor
  atKey := roundedAtKey A P
  codes := by
    intro l k hne
    by_cases hl : A.floor ≤ l.val.1 <;> by_cases hk : A.floor ≤ k.val.1
    · rw [roundedAtKey_late A P l hl, roundedAtKey_late A P k hk]
      exact A.distinct hl hk hne
    · rw [roundedAtKey_late A P l hl, roundedAtKey_early A P k (Nat.lt_of_not_le hk)]
      exact partnerDistinct_symm (P.mixedDistinct (Nat.lt_of_not_le hk) hl)
    · rw [roundedAtKey_early A P l (Nat.lt_of_not_le hl), roundedAtKey_late A P k hk]
      exact P.mixedDistinct (Nat.lt_of_not_le hl) hk
    · rw [roundedAtKey_early A P l (Nat.lt_of_not_le hl), roundedAtKey_early A P k (Nat.lt_of_not_le hk)]
      exact P.codes (Nat.lt_of_not_le hl) (Nat.lt_of_not_le hk) hne
  size := by
    obtain ⟨C,hC⟩ := P.size
    refine ⟨max (partnerPortWindowConstant 6) C, 6, fun l => ?_⟩
    by_cases hl : A.floor ≤ l.val.1
    · rw [roundedAtKey_late A P l hl]
      exact ⟨le_max_left _ _,rfl⟩
    · rw [roundedAtKey_early A P l (Nat.lt_of_not_le hl)]
      have h := hC l (Nat.lt_of_not_le hl)
      exact ⟨h.1.trans (le_max_right _ _), h.2⟩
  physical := by
    intro a ha n
    filter_upwards [eventually_ge_atTop A.floor, eventually_roundedPhysicalContacts (B := B) a ha n]
      with j hj hphys l hl
    subst j
    let E := (A.select l hj).val
    rw [roundedAtKey_late A P l hj]
    exact hphys l rfl E.ready E.entrance (D (A.stage l.val.1)).C_frame E.contact E.decay E.terminal
  dense := by
    intro i ε hε
    filter_upwards [eventually_ge_atTop A.floor, stagedStationaryMesh_eventually_dense A.cofinal i ε hε]
      with j hj hdense l hl
    subst j
    let p := D (A.stage l.val.1)
    rw [roundedAtKey_late A P l hj, A.inputs_mesh l hj]
    exact hdense (A.layout l hj) p.C p.A p.C_gt_one p.C_price p.A_large
  cutoff := by
    intro ε hε
    filter_upwards [eventually_ge_atTop A.floor, eventually_roundedCutoffExponent_le A.cofinal hε]
      with j hj he l hl
    subst j
    rw [roundedAtKey_late A P l hj]
    let E := (A.select l hj).val
    exact (Nat.cast_le.mpr E.cutoff_le).trans ((A.cutoff l hj).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (add_le_add le_rfl he)))
  degree := by
    intro ε hε
    filter_upwards [eventually_ge_atTop A.floor, stagedStationaryMesh_eventually_degree A.subpower ε hε]
      with j hj hdegree l hl
    subst j
    let p := D (A.stage l.val.1)
    rw [roundedAtKey_late A P l hj, A.inputs_mesh l hj]
    exact hdegree (A.layout l hj) p.C p.A p.C_gt_one p.C_price p.A_large

/-- The assembled family exposes the exact selected tail contact.
Its acceptance proof is `(A.select l hl).property`. -/
theorem RoundedTail.family_atKey {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies)
    (copy : Fin copies) (hfloor : charts.floor ≤ B.clock.s.floor)
    (l : Live B) (hl : A.floor ≤ l.val.1) :
    (A.family P charts copy hfloor).atKey l = A.inputs l hl :=
  roundedAtKey_late A P l hl

theorem RoundedTail.family_atKey_early {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies)
    (copy : Fin copies) (hfloor : charts.floor ≤ B.clock.s.floor)
    (l : Live B) (hl : l.val.1 < A.floor) :
    (A.family P charts copy hfloor).atKey l = P.atKey l hl :=
  roundedAtKey_early A P l hl

end QG.Scalar.Microscopic.PhysicalStationaryOpening
