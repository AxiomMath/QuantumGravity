import QG.Scalar.BlackHoles.Microscopic.Clocks.FullEntranceMenu
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSelectedEntrance

/-! Retain the tested full entrance and the marked strong exits on the same signed dyad and
on its installed rounded table. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

open QG.Canonical.BH.IdleLaw (Live entry Sorted)
open QG.Canonical.PartnerPorts
open PhysicalShapeDemand (LiveKey)
open QG.Scalar.Evaporation.TerminalSelectedEntrance (fullFinish)

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {D : ℕ → StageDesign} {A q : ℝ} {gap δ debit : ℕ → ℝ} {hmesh : mesh B.clock.s}
  {ready : ℕ → ℕ → Prop}

/-- The surjective entrance belongs to the original menu whose mixer
and both first-hit tests are saved on the selected rounded contact. -/
def FullSignedSelection (D : ℕ → StageDesign) (gap δ debit : ℕ → ℝ)
    (hmesh : mesh B.clock.s) (q : ℝ) (k j : ℕ)
    (E : RoundedDyad (B := B) D (terminalDateBudget D δ debit) k j) : Prop :=
  ∃ hstep : 1 / 2 ≤ B.clock.s.ζ j * r j,
    letI := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
    ∃ M : ∀ l : LiveKey B j, OrderedStageMenu.{u} B ((D k).mesh (E.layout l) k) (gap k),
      (∀ l, Function.Surjective (M l).enter) ∧
      (∀ l, (E.select l).val.entrance = (M l).entrance) ∧
      (fun l => (E.select l).val.menuMixer (M l).levels) ∈ signedDyadEvent (fun l => (M l).menu) ∧
      ∀ l, ∃ (hp : (E.layout l).price = ((D k).mesh (E.layout l) k).partner)
        (R : ReadyContact B ((D k).mesh (E.layout l) k) (E.layout l) hp),
        HEq (E.select l).val.ready R ∧
        ∃ T : EarlyEntrance R (M l).entrance (M l).enter (M l).levels q,
          (E.select l).val.terminal.cutoff = T.cutoff + 1 ∧
          (E.select l).val.menuMixer (M l).levels ∈
            (M l).menu.accepts T.cost (EarlyEntrance.outer l.val.val)

variable {k j : ℕ} {E : RoundedDyad (B := B) D (terminalDateBudget D δ debit) k j}

theorem FullSignedSelection.toSignedSelection
    (h : FullSignedSelection.{u} D gap δ debit hmesh q k j E) :
    SignedSelection.{u} D gap δ debit hmesh q k j E := by
  obtain ⟨hstep, M, _, hU, hEvent, htests⟩ := h
  exact ⟨hstep, M, hU, hEvent, htests⟩

/-- The full orientation rank bound belongs to the entrance of the
selected contact, after retaining the original order and physical rate. -/
theorem FullSignedSelection.orientation_rankGap
    (h : FullSignedSelection.{u} D gap δ debit hmesh q k j E) (l : LiveKey B j) :
    let d := (D k).mesh (E.layout l) k
    Real.log ((E.select l).val.entrance.orient : ℝ) + gap k * r l.val.val.1 ^ 2
      ≤ d.rate * mass l.val.val (entry d B) ^ 2 := by
  obtain ⟨_, M, hsurj, hU, _, _⟩ := h
  dsimp only
  rw [hU l]
  exact (M l).fullOrientation_rankGap (hsurj l)

/-- One cofinal signed tail, with its original full tested entrances and
the strong finish of each selected contact on its common exterior. -/
structure FullSignedTail (B : QG.Canonical.BH.System w f J F) (A q : ℝ)
    (gap δ : ℕ → ℝ) (hmesh : mesh B.clock.s) (ready : ℕ → ℕ → Prop) where
  signed : SignedTail.{u} B A q gap δ hmesh ready
  full : ∀ j (hj : signed.tail.floor ≤ j),
    FullSignedSelection.{u} signed.design gap δ signed.debit hmesh q (signed.tail.stage j) j
      (signed.tail.dyad signed.design (terminalDateBudget signed.design δ signed.debit) j hj)
  finished : ∀ j (hj : signed.tail.floor ≤ j), ∀ l,
    fullFinish ((signed.tail.dyad signed.design
      (terminalDateBudget signed.design δ signed.debit) j hj).select l).val.inputs
      (r j ^ (-(signed.tail.stage j : ℝ)))

/-- Retain readiness for the actual selected design, including any
constraints that depend on its physical aperture and count bound. -/
theorem exists_fullSignedTail_with_design (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q)
    (hδ : ∀ k, 0 < δ k) (hgap : ∀ k, 0 < gap k)
    (supply : FullSignedStageSupply.{u} B A gap hmesh)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    (designReady : StageDesign → ℕ → ℕ → Prop)
    (hDesignReady : ∀ k (D : StageDesign), D.A = A → ∀ᶠ j in atTop, designReady D k j) :
    ∃ S : FullSignedTail.{u} B A q gap δ hmesh ready,
      ∀ j ≥ S.signed.tail.floor, designReady (S.signed.design (S.signed.tail.stage j))
        (S.signed.tail.stage j) j := by
  have h := fun k : ℕ => eventually_prepareAndSelectSignedLiveDyad (B := B) k A (δ k) (gap k) q
    hA (hδ k) (hgap k) hq hmesh
  choose D' hD debit' hdebit hprepare using h
  let accept := terminalDateBudget (B := B) D' δ debit'
  let joint (k j : ℕ) (E : RoundedDyad (B := B) D' accept k j) :=
    ready k j ∧ designReady (D' k) k j ∧ FullSignedSelection.{u} D' gap δ debit' hmesh q k j E ∧
      ∀ l, fullFinish (E.select l).val.inputs (r j ^ (-(k : ℝ)))
  have hSupply (k : ℕ) : ∀ᶠ j in atTop, ∃ E : RoundedDyad D' accept k j, joint k j E := by
    filter_upwards [hprepare k, supply k (D' k) (hD k), eventually_livePartnerLayouts hmesh,
      hReady k, hDesignReady k (D' k) (hD k), QG.Scalar.Evaporation.TerminalSelectedEntrance.eventually_fullFinish_of_selected (B := B) k (D' k)]
      with j hj hs hL hR hDesign hFinish
    obtain ⟨hstep, hj⟩ := hj
    let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
    let L (l : LiveKey B j) := (hL.1 l.val.val l.val.property l.property).some
    obtain ⟨M, hsurj, hM⟩ := hs hstep L
    obtain ⟨hp, R, hchoose⟩ := hj L
    obtain ⟨P, hEvent, hP⟩ := hchoose M hM
    let U : RoundedDyad D' accept k j := ⟨L, fun l => ⟨P l, by
      obtain ⟨_, _, _, _, hc, hd, _, _⟩ := hP l
      exact ⟨hc, hd⟩⟩⟩
    refine ⟨U, hR, hDesign, ⟨hstep, M, hsurj, fun l => (hP l).1, hEvent, ?_⟩, ?_⟩
    · intro l
      obtain ⟨_, hr, T, hcut, _, _, hMenu, _⟩ := hP l
      exact ⟨hp l, R l, hr, T, hcut, hMenu⟩
    · intro l
      obtain ⟨he, hr, T, hcut, _, _, hMenu, _⟩ := hP l
      exact hFinish l.val l.property (L l) (P l) (R l) (M l).entrance (M l).enter (hsurj l)
        (M l).levels T (M l).menu he hr hcut hMenu
  obtain ⟨R, hR⟩ := exists_roundedTail_joint D' accept hmesh joint hSupply
  let S : SignedTail.{u} B A q gap δ hmesh ready :=
    ⟨D', debit', fun k => ⟨hD k, hdebit k⟩, R,
      fun j hj => ⟨(hR j hj).1, (hR j hj).2.2.1.toSignedSelection⟩⟩
  exact ⟨⟨S, fun j hj => (hR j hj).2.2.1, fun j hj => (hR j hj).2.2.2⟩, fun j hj => (hR j hj).2.1⟩

/-- Use the signed selection with a full-entrance certificate on its original menu witness,
and take the strong exit estimate before rounding the stages into a cofinal tail. -/
theorem exists_fullSignedTail (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q)
    (hδ : ∀ k, 0 < δ k) (hgap : ∀ k, 0 < gap k)
    (supply : FullSignedStageSupply.{u} B A gap hmesh)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j) :
    Nonempty (FullSignedTail.{u} B A q gap δ hmesh ready) := by
  obtain ⟨S, _⟩ := exists_fullSignedTail_with_design hA hq hδ hgap supply hReady
    (fun _ _ _ => True) (fun _ _ _ => Eventually.of_forall (fun _ => trivial))
  exact ⟨S⟩

/-- The installed opening has the same full orientation rank margin as
the selected contact at every late live key. -/
theorem FullSignedTail.table_orientation_rankGap (S : FullSignedTail B A q gap δ hmesh ready)
    (defaults : EarlyRoundedDefaults S.signed.tail) {copies : ℕ}
    (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
    (hf : charts.floor ≤ B.clock.s.floor) (l : Live B) (hl : S.signed.tail.floor ≤ l.val.1) :
    let W := ((S.signed.family defaults charts copy hf).table).atKey l
    Real.log (W.orient : ℝ) + gap (S.signed.tail.stage l.val.1) * r l.val.1 ^ 2
      ≤ W.d.rate * mass l.val (entry W.d B) ^ 2 := by
  dsimp only
  rw [S.signed.table_opening defaults charts copy hf l hl]
  exact (S.full l.val.1 hl).orientation_rankGap ⟨l, rfl⟩

/-- Both marked launches follow on the opening table of the very same
signed tail, uniformly over all of its active canonical reads. -/
theorem FullSignedTail.eventually_terminalLaunch (S : FullSignedTail B A q gap δ hmesh ready)
    (p : ℝ) (hp : 0 ≤ p) :
    ∀ᶠ R : ℝ in atTop, ∀ (defaults : EarlyRoundedDefaults S.signed.tail)
      {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
      (hf : charts.floor ≤ B.clock.s.floor),
      let T := (S.signed.family defaults charts copy hf).table
      ∀ {b : Radius} {cal : Body.Calibration b} {Y : Body.Assignment f cal}
        {P : QG.Canonical.BH.IdleLaw.Placement Y T}
        {L : QG.Canonical.BH.IdleLaw.Chart P} {N : QG.Canonical.BH.IdleLaw.Link P L}
        {Occ : QG.Canonical.BH.Occupation B} {h : R ≥ Occ.first}
        (i : Bool) (Z : Sorted N Occ i h), QG.Canonical.BH.IdleLaw.terminalLaunch Z (R ^ (-p)) :=
  QG.Scalar.Evaporation.TerminalSelectedEntrance.eventually_terminalLaunch S.signed.tail S.finished p hp

end QG.Scalar.Microscopic.PhysicalStationaryOpening
