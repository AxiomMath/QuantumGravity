import QG.Scalar.Integration.Emission.RegisteredDrawDyad
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSignedTable

/-! Retain the signed tests and full launch on the supplied rounded table. -/

noncomputable section

open Set
open scoped Classical Matrix.Norms.L2Operator Topology

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Live entry)
open QG.Scalar.Microscopic QG.Scalar.Microscopic.PhysicalStationaryOpening QG.Scalar.Microscopic.PhysicalShapeDemand
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests success)
open QG.Scalar.Evaporation.TerminalSelectedEntrance (fullFinish)
open QG.Scalar.Evaporation.TerminalSparseDebit (sparseDebit_pos)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : Canonical.BH.System w f J F} {available : ℕ → StageDesign → ℕ → Prop}

/-- The supplied tests accept both copies and both early costs on the selected contact,
which also clears the full launch at its terminal. -/
def FlightPass (tests : StageTests.{u} B available) (hσ : sigmaRate F ≤ 0.0036) (q : ℝ)
    {k : ℕ} {D : StageDesign} {l : Live B} {L : LivePartnerLayout B.clock.s l.val}
    (E : RoundedContact B l L k D) : Prop :=
  let d := D.mesh L k
  fullFinish E.inputs (r l.val.1 ^ (-(k : ℝ))) ∧
    ∃ (ha : available k D l.val.1)
      (hc : l.val.2.1 ^ 2 + 1/16 * r l.val.1 ^ 2 ≤ d.rate * mass l.val (entry d B) ^ 2),
      let T := tests k D l ha L hc E.ready
      let M := T.ordered (l := l) hσ hc
      T.passed E ∧
        ∃ A : EarlyEntrance E.ready M.entrance M.enter M.levels q,
          E.terminal.cutoff = A.cutoff + 1 ∧
            E.menuMixer M.levels ∈ M.menu.accepts A.cost (EarlyEntrance.outer l.val)

variable {tests : StageTests.{u} B available} {hσ : sigmaRate F ≤ 0.0036} {q : ℝ}

theorem FlightPass.success {k : ℕ} {D : StageDesign} {l : Live B}
    {L : LivePartnerLayout B.clock.s l.val} {E : RoundedContact B l L k D}
    (h : FlightPass tests hσ q E) : success tests E := by
  obtain ⟨hfinish, ha, hc, hpassed, _⟩ := h
  exact ⟨⟨ha, hc, hpassed⟩, hfinish⟩

variable {D : ℕ → StageDesign} {δ : ℕ → ℝ}

/-- The pointwise certificates supply the joint signed event and ordered entrance
at every key of the given dyad. -/
theorem fullSignedSelection_of_flightPasses (hmesh : mesh B.clock.s)
    (T : RoundedTail (B := B) D (terminalDateBudget D δ timedDebit))
    (passes : ∀ (l : Live B) (hl : T.floor ≤ l.val.1),
      FlightPass tests hσ q (T.select l hl).val)
    (j : ℕ) (hj : T.floor ≤ j) (hstep : 1/2 ≤ B.clock.s.ζ j * r j) :
    FullSignedSelection.{u} D (fun _ => 1/16) δ timedDebit hmesh q (T.stage j) j
      (T.dyad D (terminalDateBudget D δ timedDebit) j hj) := by
  let _ := liveDyadFintype (B := B) (hmesh.2.2 j).1 hstep
  let E := T.dyad D (terminalDateBudget D δ timedDebit) j hj
  have hpass (l : LiveKey B j) : FlightPass tests hσ q (E.select l).val := by
    obtain ⟨l, rfl⟩ := l
    exact passes l hj
  choose ha hc htests using fun l => (hpass l).2
  let M (l : LiveKey B j) :=
    (tests (T.stage j) (D (T.stage j)) l.val (ha l) (E.layout l) (hc l) (E.select l).val.ready).ordered
      (l := l.val) hσ (hc l)
  refine ⟨hstep, M, fun _ y => ⟨y, rfl⟩, fun l => (htests l).1.1,
    fun l => (htests l).1.2, ?_⟩
  intro l
  exact ⟨(E.select l).val.price, (E.select l).val.ready, HEq.rfl, (htests l).2⟩

variable {A : ℝ} {ready : ℕ → ℕ → Prop} (hmesh : mesh B.clock.s)
    (T : RoundedTail (B := B) D (terminalDateBudget D δ timedDebit))
    (hD : ∀ k, (D k).A = A)
    (hready : ∀ j ≥ T.floor, ready (T.stage j) j)
    (hstep : ∀ j ≥ T.floor, 1/2 ≤ B.clock.s.ζ j * r j)
    (passes : ∀ (l : Live B) (hl : T.floor ≤ l.val.1), FlightPass tests hσ q (T.select l hl).val)

/-- Package the given rounded tail with its original designs, debit and contacts. -/
def fullSignedTail_of_flightPasses : FullSignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
  let full (j : ℕ) (hj : T.floor ≤ j) :=
    fullSignedSelection_of_flightPasses hmesh T passes j hj (hstep j hj)
  let S : SignedTail.{u} B A q (fun _ => 1/16) δ hmesh ready :=
    ⟨D, timedDebit, fun k => ⟨hD k, sparseDebit_pos (Records.refiningMesh k).positive.2.2.2.2.2.1⟩,
      T, fun j hj => ⟨hready j hj, (full j hj).toSignedSelection⟩⟩
  ⟨S, full, by
    rintro j hj ⟨l, rfl⟩
    exact ((passes l hj).success).2⟩

/-- Every contact of the packaged tail passes the initially supplied tests. -/
theorem fullSignedTail_of_flightPasses_success :
    let S := (fullSignedTail_of_flightPasses hmesh T hD hready hstep passes).signed
    ∀ (l : Live B) (hl : S.tail.floor ≤ l.val.1), success tests (S.tail.select l hl).val :=
  fun l hl => (passes l hl).success

end QG.Scalar.Integration.RegisteredEmission
