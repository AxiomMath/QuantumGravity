import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedBodies
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySelectedDatedExit
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedTable

/-! The signed terminal menu, both Page schedules and the actual body
choices are retained by one common draw. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH (sourceEnd)
open QG.Canonical.BH.IdleLaw (Live)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalSelectedTerminalBodies

open PhysicalSelectedFilling (StageFilling)
open PhysicalCommonStageInterior (Fixed exists_fixed)
open PhysicalStationaryOpening (StageDesign FullSignedTail)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests success)
open PhysicalCutCenter (CofinalVisitParameters CofinalVisitReady)
open QG.Scalar.Evaporation.TerminalPeakFixedWindow (PageVisitAgeBound)

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {τ A q maxTime : ℝ}
  {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → StageDesign → ℕ → Prop}
  (W : ∀ k, StageFilling B p τ k) (tests : StageTests.{u} B available)

/-- The common rounded table, preserving the original tests, both
marked schedules and both body graph requirements on every late key. -/
structure Selected (hmax₀ : 0 < maxTime) extends
    FullSignedTail.{u} B A q (fun _ => 1 / 16) δ hmesh ready where
  debit : signed.debit = fun k => QG.Scalar.Evaporation.TerminalSparseDebit.sparseDebit
    (QG.Scalar.Records.refiningMesh k).rate
  hard : ∀ k, Fixed B p τ k (signed.design k) (W k).rate (W k).count
    (W k).exteriorRadius (W k).bound
  bodyReady : ∀ (l : Live B), signed.tail.floor ≤ l.val.1 →
    let k := signed.tail.stage l.val.1
    (W k).Ready (signed.design k) l.val.1 ∧ (hard k).Ready l.val.1
  datedReady : ∀ (l : Live B), signed.tail.floor ≤ l.val.1 →
    (signed.design (signed.tail.stage l.val.1)).datedExitReady B (signed.tail.stage l.val.1) l.val.1
  stageWidth : ∀ᶠ j : ℕ in atTop, (signed.design (signed.tail.stage j)).C ≤ r j ^ (1 / 5 : ℝ)
  tested : ∀ (l : Live B) (hl : signed.tail.floor ≤ l.val.1), success tests (signed.tail.select l hl).val
  page : ∀ i : Bool, ∃ C : CofinalVisitParameters B i,
    PageVisitAgeBound C ∧ Nonempty (CofinalVisitReady C signed.tail maxTime hmax₀)

/-- The normalized sparse release time tends to zero along the same stages
that supply the selected body and the two marked Page schedules. -/
theorem Selected.sparseTime_zero {hmax₀ : 0 < maxTime}
    (V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀) :
    Tendsto (fun j => QG.Scalar.Evaporation.TerminalSparseFlight.sparseTime (V.signed.tail.stage j)) atTop (𝓝 0) :=
  QG.Scalar.Evaporation.TerminalSparseFlight.sparseTime_zero.comp V.signed.tail.cofinal

/-- Place the full physical body readiness in the timed terminal test
selector, which already retains both Page horizons for the same table. -/
theorem exists_selected (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2048)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k)
    (hσ : sigmaRate F ≤ 0.0036)
    (hsupply : ∀ k D, D.A = A → ∀ᶠ j in atTop, available k D j)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    (hmax₀ : 0 < maxTime) (hmax : ∀ i : Bool, pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    Nonempty (Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀) := by
  let V (k : ℕ) (D : StageDesign) := Classical.choice <|
    exists_fixed (B := B) p k D hτ hτ' (W k).count_pos.le
      (W k).exteriorRadius_pos (W k).exteriorRadius_lt (rate := (W k).rate) (bd := (W k).bound)
  let physical (k : ℕ) (D : StageDesign) (j : ℕ) : Prop :=
    available k D j ∧ ((W k).Ready D j ∧ (V k D).Ready j) ∧ D.datedExitReady B k j
  let physicalTests : StageTests.{u} B physical :=
    fun k D l ha L hc E => tests k D l ha.1 L hc E
  have physicalSupply (k : ℕ) (D : StageDesign) (hD : D.A = A) :
      ∀ᶠ j in atTop, physical k D j :=
    (hsupply k D hD).and
      ((((W k).eventually_ready hτ (hτ'.trans (by norm_num)) D).and ((V k D).eventually_ready hτ hτ')).and
        (D.eventually_datedExitReady (B := B) k))
  obtain ⟨S, hDebit, hWidth, hTests, hPage⟩ := QG.Scalar.Evaporation.TerminalSignedTable.exists_timed_fullTable A q δ hA hq hδ hmesh hσ
    physicalTests physicalSupply ready hReady hmax₀ hmax
  refine ⟨⟨S, hDebit, fun k => V k (S.signed.design k), ?_, ?_, hWidth, ?_, hPage⟩⟩
  · intro l hl
    obtain ⟨⟨ha, _, _⟩, _⟩ := hTests l hl
    exact ha.2.1
  · intro l hl
    obtain ⟨⟨ha, _, _⟩, _⟩ := hTests l hl
    exact ha.2.2
  · intro l hl
    obtain ⟨⟨ha, hcap, hpassed⟩, hFinish⟩ := hTests l hl
    exact ⟨⟨ha.1, hcap, hpassed⟩, hFinish⟩

end QG.Scalar.Microscopic.PhysicalSelectedTerminalBodies
