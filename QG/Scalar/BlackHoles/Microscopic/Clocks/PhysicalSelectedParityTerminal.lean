import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityReadiness

/-! Carry parity geometry, rank and interior readiness through one signed draw. -/

noncomputable section

open Filter QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BH (sourceEnd)
open QG.Canonical.BH.IdleLaw (Live)
open QG.Canonical.BH.Page (pageDate)
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalSelectedParitySource

open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedTerminalBodies (Selected)
open PhysicalStationaryOpening (StageDesign)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests success)

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b} {τ A q maxTime : ℝ}
  {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → StageDesign → ℕ → Prop}
  (W : ∀ k, StageFilling B p τ k) (tests : StageTests.{u} B available)
  (hmax₀ : 0 < maxTime)

/-- The original signed selection and the parity installation readiness on its
same selected stages. The added readiness is a preselection condition. -/
structure Selection where
  selected : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀
  fixed : ∀ k, Fixed (W k) (selected.signed.design k)
  parityReady : ∀ key : Live B, selected.signed.tail.floor ≤ key.val.1 →
    (fixed (selected.signed.tail.stage key.val.1)).Ready key.val.1

/-- Restrict the existing availability before selecting. This keeps the
original terminal tests, both Page schedules and the selected exit decoder. -/
theorem exists_selection (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2048)
    (hA : 8 * Real.pi + 2 < A) (hq : 5 ≤ q) (hδ : ∀ k, 0 < δ k)
    (hσ : sigmaRate F ≤ 0.0036)
    (hsupply : ∀ k D, D.A = A → ∀ᶠ j in atTop, available k D j)
    (hReady : ∀ k, ∀ᶠ j in atTop, ready k j)
    (hmax : ∀ i : Bool, pageDate B.pair F i - sourceEnd B.pair i < maxTime) :
    Nonempty (Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready)
      W tests hmax₀) := by
  let H (k : ℕ) (D : StageDesign) := Classical.choice (exists_fixed (W k) D hτ hτ')
  let eligible (k : ℕ) (D : StageDesign) (j : ℕ) : Prop := available k D j ∧ (H k D).Ready j
  let parityTests : StageTests.{u} B eligible :=
    fun k D s h L hc E => tests k D s h.1 L hc E
  have hSupply (k : ℕ) (D : StageDesign) (hD : D.A = A) : ∀ᶠ j in atTop, eligible k D j :=
    (hsupply k D hD).and ((H k D).eventually_ready hτ hτ')
  obtain ⟨S⟩ := PhysicalSelectedTerminalBodies.exists_selected
    (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready)
    W parityTests hτ hτ' hA hq hδ hσ hSupply hReady hmax₀ hmax
  let V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀ :=
    { toFullSignedTail := S.toFullSignedTail
      debit := S.debit
      hard := S.hard
      bodyReady := S.bodyReady
      datedReady := S.datedReady
      stageWidth := S.stageWidth
      tested := fun key hk => by
        obtain ⟨⟨h, hc, hPassed⟩, hFinish⟩ := S.tested key hk
        exact ⟨⟨h.1, hc, hPassed⟩, hFinish⟩
      page := S.page }
  refine ⟨⟨V, fun k => H k (S.signed.design k), ?_⟩⟩
  intro key hk
  obtain ⟨⟨h, _, _⟩, _⟩ := S.tested key hk
  exact h.2

end QG.Scalar.Microscopic.PhysicalSelectedParitySource
