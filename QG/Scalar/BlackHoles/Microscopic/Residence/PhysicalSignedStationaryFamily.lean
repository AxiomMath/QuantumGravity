import QG.Scalar.BlackHoles.Microscopic.Residence.PhysicalSignedStageTable

/-! Install the one signed selection in the original opening table. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open QG.Canonical.PartnerPorts
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.PhysicalStationaryOpening

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {A q : ℝ} {gap δ : ℕ → ℝ} {hmesh : mesh B.clock.s}
  {ready : ℕ → ℕ → Prop}

/-- The contact, terminal date and full signed tests are retained on
each dyad of the selected tail. -/
structure SignedTail (B : QG.Canonical.BH.System w f J F) (A q : ℝ)
    (gap δ : ℕ → ℝ) (hmesh : mesh B.clock.s) (ready : ℕ → ℕ → Prop) where
  design : ℕ → StageDesign
  debit : ℕ → ℝ
  margins : ∀ k, (design k).A = A ∧ 0 < debit k
  tail : RoundedTail (B := B) design (terminalDateBudget design δ debit)
  selected : ∀ j (hj : tail.floor ≤ j), ready (tail.stage j) j ∧
    SignedSelection.{u} design gap δ debit hmesh q (tail.stage j) j
      (tail.dyad design (terminalDateBudget design δ debit) j hj)

theorem exists_signedTail (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q)
    (hδ : ∀ k, 0 < δ k) (hgap : ∀ k, 0 < gap k)
    (supply : SignedStageSupply.{u} B A gap hmesh)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j) :
    Nonempty (SignedTail.{u} B A q gap δ hmesh ready) := by
  obtain ⟨D, debit, hD, R, hR⟩ :=
    exists_roundedTail_signed gap δ A q hA hq hδ hgap hmesh supply ready hReady
  exact ⟨⟨D, debit, hD, R, hR⟩⟩

variable (S : SignedTail B A q gap δ hmesh ready)
  (defaults : EarlyRoundedDefaults S.tail)
  {copies : ℕ} (charts : PhysicalShapeDyads.Family B copies)
  (copy : Fin copies) (hfloor : charts.floor ≤ B.clock.s.floor)

/-- Both transmissions and all physical opening fields come from the
selected contacts and the same exterior completion at every late key. -/
def SignedTail.family : Family B := S.tail.family defaults charts copy hfloor

theorem SignedTail.family_input (l : Live B) (hl : S.tail.floor ≤ l.val.1) :
    (S.family defaults charts copy hfloor).atKey l = (S.tail.select l hl).val.inputs :=
  S.tail.family_atKey defaults charts copy hfloor l hl

theorem SignedTail.table_opening (l : Live B) (hl : S.tail.floor ≤ l.val.1) :
    (S.family defaults charts copy hfloor).table.atKey l =
      opening charts copy (late charts hfloor l) (S.tail.select l hl).val.inputs := by
  change opening charts copy (late charts hfloor l)
    ((S.family defaults charts copy hfloor).atKey l) = _
  rw [S.family_input defaults charts copy hfloor l hl]

theorem SignedTail.table_noSlots (l : Live B) (hl : S.tail.floor ≤ l.val.1) :
    ((S.family defaults charts copy hfloor).table.atKey l).noSlots =
      (S.tail.select l hl).val.terminal.cutoff + terminalExtraSlots (r l.val.1) := by
  rw [S.table_opening defaults charts copy hfloor l hl]
  rfl

end QG.Scalar.Microscopic.PhysicalStationaryOpening
