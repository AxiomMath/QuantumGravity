import QG.Scalar.BlackHoles.Microscopic.Clocks.SignedFullEntrance
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedMenu
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalTimedEntrance
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPeakFixedWindow

/-! One physical rounded table for both pulses. The selected
menus are evaluated on the same ready data as the actual contacts,
and the full launch and both Page thresholds survive selection. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open QG.Canonical.BH (sourceEnd)
open QG.Canonical.BH.IdleLaw (Live entry)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical ENNReal Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Evaporation.TerminalSignedTable

open QG.Scalar.Microscopic PhysicalStationaryOpening PhysicalShapeDemand PhysicalCutCenter
open private eventually_setting_step from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerSettingCode
open TerminalSparseDebit TerminalTimedEntrance
open TerminalAdmission TerminalSelectedEntrance TerminalSignedMenu TerminalPeakFixedWindow

set_option autoImplicit false

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {available : ℕ → StageDesign → ℕ → Prop}

/-- Use the original mesh and allocation, before any mixer or occupied
net is selected. The caller may use the proved rank gap when inserting
the ordered occupied basis. -/
abbrev StageTests (B : QG.Canonical.BH.System w f J F) (available : ℕ → StageDesign → ℕ → Prop) :=
  ∀ (k : ℕ) (D : StageDesign) (l : Live B), available k D l.val.1 →
    ∀ L : LivePartnerLayout B.clock.s l.val,
      let d := D.mesh L k
      l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2 →
      ReadyContact B d L rfl → TerminalSignedMenu.Tests.{u} B k d

/-- The *supplied* tests, read back directly from the selected
contact, pass in both signs. The same choice clears the full launch
at its actual terminal date. -/
def success (tests : StageTests B available)
    {k : ℕ} {D : StageDesign} {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    (E : RoundedContact B l L k D) : Prop :=
  let d := D.mesh L k
  (∃ (ha : available k D l.val.1)
    (hc : l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2),
    (tests k D l ha L hc E.ready).passed E) ∧
  fullFinish E.inputs (r l.val.1 ^ (-(k : ℝ)))

set_option maxHeartbeats 2000000 in
/-- The physical preselection tests, two launch tests, the design
constant bound and both Page readiness requirements use one and the
same dyad. The additional scheduling requirements can be set before
this draw. -/
theorem exists_timed_fullTable (A q : ℝ) (δ : ℕ → ℝ)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k)
    (hmesh : mesh B.clock.s) (hσ : sigmaRate F ≤ 0.0036)
    (tests : StageTests.{u} B available)
    (hsupply : ∀ k D, D.A = A → ∀ᶠ j in atTop, available k D j)
    (ready : ℕ → ℕ → Prop) (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : ∀ i : Bool, pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    ∃ U : FullSignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready,
      let S := U.signed
      S.debit = (fun k => sparseDebit (QG.Scalar.Records.refiningMesh k).rate) ∧
      (∀ᶠ j : ℕ in atTop, (S.design (S.tail.stage j)).C ≤ r j ^ (1/5 : ℝ)) ∧
      (∀ (a : Live B) (ha : S.tail.floor ≤ a.val.1), success tests (S.tail.select a ha).val) ∧
      ∀ i : Bool, ∃ C : CofinalVisitParameters B i,
        PageVisitAgeBound C ∧ Nonempty (CofinalVisitReady C S.tail maxTime hmax₀) := by
  choose D hD hprepare using fun k => exists_timed_entrance.{u} (B := B) k q hA (hδ k)
    (by norm_num : (0 : ℝ) < 1/16)
  let debit (k : ℕ) := sparseDebit (QG.Scalar.Records.refiningMesh k).rate
  have hd (k : ℕ) : 0 < debit k :=
    sparseDebit_pos (QG.Scalar.Records.refiningMesh k).positive.2.2.2.2.2.1
  let accept := terminalDateBudget (B := B) D δ debit
  choose C paid hage hpaid hvisit using fun i =>
    exists_cofinalVisitReady_stageSupply (D := D) (accept := accept) i hmax₀ (hmax i)
  let joint (k j : ℕ) (W : RoundedDyad D accept k j) : Prop :=
    (ready k j ∧ FullSignedSelection.{u} D (fun _ => 1/16) δ debit hmesh q k j W) ∧
      (D k).C ≤ r j ^ (1/5 : ℝ) ∧
      (∀ l, success tests (W.select l).val) ∧ paid false k j ∧ paid true k j
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/5)).comp hr
  have stage (k : ℕ) : ∀ᶠ j : ℕ in atTop, ∃ W : RoundedDyad D accept k j, joint k j W := by
    filter_upwards [hprepare k, eventually_selectOriginalLiveDyad (B := B) k (D k),
      eventually_setting_step B.clock.s hmesh, hsupply k (D k) (hD k), eventually_livePartnerLayouts hmesh,
      hReady k, hpaid false k, hpaid true k, ht.eventually_ge_atTop (D k).C,
      hr.eventually_ge_atTop 8, eventually_entry_capacity (B := B) k (D k),
      eventually_fullFinish_of_selected (B := B) k (D k)]
      with j htest hselect hstep hav hL hready hf ht' hc hR hcap hfinish
    let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
    let L (l : LiveKey B j) := (hL.1 l.val.val l.val.property l.property).some
    choose R hRdy using fun l : LiveKey B j => htest l.val l.property (L l)
    let H (l : LiveKey B j) := hcap l.val l.property (L l)
    let T (l : LiveKey B j) := tests k (D k) l.val (l.property.symm ▸ hav) (L l) (H l) (R l)
    let M (l : LiveKey B j) := (T l).ordered (l := l.val) hσ (H l)
    have hb : (∑ l, (M l).menu.signedRejection) ≤ 1/8 :=
      signed_budget hR (hmesh.2.2 j).1 hstep (d := fun l => (D k).mesh (L l) k) T
    choose X hdate using fun l => hRdy l (M l)
    let menu := fun l => (M l).menu
    have hlocal (l : LiveKey B j) : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (r l.val.val.1) := by
      rw [l.property]
      exact_mod_cast ENNReal.ofReal_le_ofReal ((by norm_num : (2 : ℝ) ≤ 8).trans hR)
    have hsupp : (∑ l, ∑ a, (menu l).budget a) ≤ 1/2 := by
      refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ =>
        show (∑ a, (menu l).budget a) ≤ (menu l).signedRejection from
          le_add_of_nonneg_left (by positivity))).trans (hb.trans ?_)
      rw [one_div, one_div]
      exact ENNReal.inv_le_inv.mpr (by norm_num)
    obtain ⟨E, hevent, hE⟩ := hselect (hmesh.2.2 j).1 hstep L (fun _ => rfl) R
      (fun l => (M l).entrance) (fun l => (M l).space) (fun l => (M l).enter)
      (fun l => (M l).levels) q hq X (fun l => (M l).fibre) (fun l => (M l).Supplement)
      menu (fun l => (M l).accuracy) hsupp (signedDyadEvent menu) (isOpen_signedDyadEvent menu)
      (measure_signedDyadEvent_compl_le_quarter menu hlocal hb)
    let W : RoundedDyad D accept k j :=
      ⟨L, fun l => ⟨E l, by
        obtain ⟨_, _, hcut, hentry, _⟩ := hE l
        exact ⟨hentry, hcut ▸ hdate l⟩⟩⟩
    refine ⟨W, ⟨hready, hstep, M, fun _ y => ⟨y, rfl⟩, fun l => (hE l).1, hevent, ?_⟩, hc, ?_, hf, ht'⟩
    · intro l
      obtain ⟨_, heq, hcut, _, hmenu⟩ := hE l
      exact ⟨rfl, R l, heq, X l, hcut, hmenu⟩
    · intro l
      obtain ⟨hU, hRdy, hcut, _, hmenu⟩ := hE l
      constructor
      · refine ⟨l.property.symm ▸ hav, H l, ?_⟩
        have heq : (E l).ready = R l := eq_of_heq hRdy
        change (tests k (D k) l.val _ (L l) (H l) (E l).ready).passed (E l)
        rw [heq]
        exact ⟨hU, hevent l⟩
      · change fullFinish (E l).inputs (r l.val.val.1 ^ (-(k : ℝ)))
        rw [l.property]
        exact hfinish l.val l.property (L l) (E l) (R l) (M l).entrance (M l).enter
          (fun y => ⟨y, rfl⟩) (M l).levels (X l) (M l).menu hU hRdy hcut hmenu
  obtain ⟨T, hT⟩ := exists_roundedTail_joint D accept hmesh joint stage
  let S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
    ⟨D, debit, fun k => ⟨hD k, hd k⟩, T, fun j hj => ⟨(hT j hj).1.1, (hT j hj).1.2.toSignedSelection⟩⟩
  let U : FullSignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
    ⟨S, fun j hj => (hT j hj).1.2, by
      rintro j hj ⟨a, rfl⟩
      exact ((hT a.val.1 hj).2.2.1 ⟨a, rfl⟩).2⟩
  refine ⟨U, rfl, ?_, fun a ha => (hT a.val.1 ha).2.2.1 ⟨a, rfl⟩,
    fun i => ⟨C i, hage i, hvisit i T ?_⟩⟩
  · filter_upwards [eventually_ge_atTop T.floor] with j hj
    exact (hT j hj).2.1
  · intro j hj
    cases i
    · exact (hT j hj).2.2.2.1
    · exact (hT j hj).2.2.2.2

/-- Keep the specified debit on the underlying signed selection. -/
theorem exists_timed_signedTable (A q : ℝ) (δ : ℕ → ℝ)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k)
    (hmesh : mesh B.clock.s) (hσ : sigmaRate F ≤ 0.0036)
    (tests : StageTests.{u} B available)
    (hsupply : ∀ k D, D.A = A → ∀ᶠ j in atTop, available k D j)
    (ready : ℕ → ℕ → Prop) (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : ∀ i : Bool, pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    ∃ S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready,
      S.debit = (fun k => sparseDebit (QG.Scalar.Records.refiningMesh k).rate) ∧
      (∀ᶠ j : ℕ in atTop, (S.design (S.tail.stage j)).C ≤ r j ^ (1/5 : ℝ)) ∧
      (∀ (a : Live B) (ha : S.tail.floor ≤ a.val.1), success tests (S.tail.select a ha).val) ∧
      ∀ i : Bool, ∃ C : CofinalVisitParameters B i,
        PageVisitAgeBound C ∧ Nonempty (CofinalVisitReady C S.tail maxTime hmax₀) := by
  obtain ⟨U, hU⟩ := exists_timed_fullTable A q δ hA hq hδ hmesh hσ tests hsupply ready
    hReady hmax₀ hmax
  exact ⟨U.signed, hU⟩

/-- The joint test and launch conclusion alone, forgetting the explicit
value of the sparse debit. -/
theorem exists_signedTable (A q : ℝ) (δ : ℕ → ℝ)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k)
    (hmesh : mesh B.clock.s) (hσ : sigmaRate F ≤ 0.0036)
    (tests : StageTests.{u} B available)
    (hsupply : ∀ k D, D.A = A → ∀ᶠ j in atTop, available k D j)
    (ready : ℕ → ℕ → Prop) (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    {maxTime : ℝ} (hmax₀ : 0 < maxTime)
    (hmax : ∀ i : Bool, pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    ∃ S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready,
      (∀ᶠ j : ℕ in atTop, (S.design (S.tail.stage j)).C ≤ r j ^ (1/5 : ℝ)) ∧
      (∀ (a : Live B) (ha : S.tail.floor ≤ a.val.1), success tests (S.tail.select a ha).val) ∧
      ∀ i : Bool, ∃ C : CofinalVisitParameters B i,
        PageVisitAgeBound C ∧ Nonempty (CofinalVisitReady C S.tail maxTime hmax₀) := by
  obtain ⟨S, _, hS⟩ := exists_timed_signedTable A q δ hA hq hδ hmesh hσ tests hsupply ready
    hReady hmax₀ hmax
  exact ⟨S, hS⟩

section Application

variable {A q : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {tests : StageTests.{u} B available}
  (S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready)
  (hS : ∀ (a : Live B) (ha : S.tail.floor ≤ a.val.1), success tests (S.tail.select a ha).val)

include hS in
/-- Both physical launches and arrivals at every requested power.
The only occupied-law input is the measured concentration before the
opening. All dyads, including the clock and Page choices, stay fixed. -/
theorem eventually_arrive_and_launch
    (defaults : EarlyRoundedDefaults S.tail)
    {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hfloor : charts.floor ≤ B.clock.s.floor)
    (Occ : QG.Canonical.BH.Occupation B)
    (hσ : sigmaRate F ≤ 0.0036)
    (hstage : ∀ᶠ j : ℕ in atTop, (S.design (S.tail.stage j)).C ≤ r j ^ (1/5 : ℝ))
    (hsource : ∀ (i : Bool), ∀ η > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ h : R ≥ Occ.first, ∀ v : Letters.E, ‖v‖ = 1 →
        1 - R ^ (-p) ≤
          (B.Y.μ (QG.Canonical.BH.startTime B R)
            (QG.Canonical.BH.IdleLaw.actualAt Occ i h (QG.Canonical.BH.startTime B R) v)).real
            (PhysicalArrival.sourceLabels B i R η)) :
    ∀ ε > (0 : ℝ), ∀ p > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i : Bool, ∀ h : R ≥ Occ.first,
      let T := (S.family defaults charts copy hfloor).table
      QG.Canonical.BH.IdleLaw.arrive (T := T) Occ i h (R ^ (-p)) ε ∧
      ∀ {b : Radius} {π : Body.Calibration b} {Y : Body.Assignment f π}
        {P : QG.Canonical.BH.IdleLaw.Placement Y T}
        {L : QG.Canonical.BH.IdleLaw.Chart P} {N : QG.Canonical.BH.IdleLaw.Link P L}
        (Z : QG.Canonical.BH.IdleLaw.Sorted N Occ i h),
        QG.Canonical.BH.IdleLaw.terminalLaunch Z (R ^ (-p)) := by
  intro ε hε p hp
  have hcount (a : Live B) (ha : S.tail.floor ≤ a.val.1) :
      (S.tail.select a ha).val.entrance.orient ≤ admissionSize F (S.tail.stage a.val.1) a.val := by
    obtain ⟨hav, hc, hU, _⟩ := (hS a ha).1
    rw [hU]
    exact (tests _ _ _ hav _ hc _).admitted
  have harr := fun i => arrive_on_admitted_table S.tail defaults charts copy hfloor Occ i hσ
    hstage hcount (hsource i) ε hε p hp
  have hlaunch := eventually_terminalLaunch S.tail (by
    rintro j hj ⟨a, rfl⟩
    exact (hS a hj).2) p hp.le
  filter_upwards [harr false, harr true, hlaunch] with R hf ht hl i h T
  refine ⟨?_, fun Z => hl defaults charts copy hfloor i Z⟩
  cases i
  · exact hf h
  · exact ht h

end Application

end QG.Scalar.Evaporation.TerminalSignedTable
