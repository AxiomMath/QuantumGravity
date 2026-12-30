import QG.Scalar.BlackHoles.Microscopic.Clocks.MountedDefaultAdmission

/-! Keep the exact trim and width of the stage-zero bodies on the mounted prefix. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)

namespace QG.Scalar.Integration

open QG.Scalar.Microscopic.PhysicalStationaryOpening (FixedStageEarlyContacts StageDesign)
open QG.Scalar.Microscopic.PhysicalCommonStageInterior (exists_fixed)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedTerminalBodies (Selected)
open QG.Scalar.Microscopic.PhysicalSelectedSource (Mounting)
open QG.Scalar.Microscopic.PhysicalSelectedFeed (Front)
open QG.Scalar.Microscopic.MountedDefaultAdmission (defaultAdmission installed mounting pointData_of_ready)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {a : QG.Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
    {incidents : IncidentCalibration.OnInputs a}
    {τ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
    {available : ℕ → StageDesign → ℕ → Prop}
    {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
    (V : Selected (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
    {n : ℕ} (charts : QG.Scalar.Microscopic.PhysicalShapeDyads.Family B n) (copy : Fin n)
    (hf : charts.floor ≤ B.clock.s.floor)
    [SFinite (a.released.placement (r 0)).labelMeasure]
    [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
    [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]

/-- The stage-zero mounting retains the front, the default admission certificate,
and the installed bodies' exact trim and width. -/
theorem exists_stageZero_mounting_at_with_width {D₀ : StageDesign}
    (P₀ : FixedStageEarlyContacts V.signed 0 D₀)
    (assigned : Assigned x f) (hτ : τ ∈ Ioc 0 (1/2048))
    (front : ∀ s : Live B, Front incidents (V.signed.family P₀.defaults charts copy hf) s)
    (ready : ∀ j ≥ B.clock.s.floor, (W 0).Ready D₀ j) :
    ∃ M : Mounting V P₀.defaults charts copy hf incidents,
      (∀ s : Live B, M.front s = front s) ∧
      QG.Scalar.Microscopic.PhysicalSelectedNativeLink.DefaultAdmission V P₀.defaults charts copy hf M ∧
      ∀ (s : Live B) (hs : s.val.1 < V.signed.tail.floor),
        (M.earlyBodies s hs).bodies.τ = τ ∧
        (M.earlyBodies s hs).bodies.C = QG.Scalar.Microscopic.PhysicalSelectedBodyWidth.width 0 D₀ (W 0).count := by
  let data (s : Live B) (hs : s.val.1 < V.signed.tail.floor) :=
    Classical.choice (pointData_of_ready V P₀ charts copy hf s hs (ready _ s.property.1.1))
  let dates := P₀.datedExitReady_stage_zero
  obtain ⟨H⟩ := exists_fixed (B := B) p 0 D₀ hτ.1 hτ.2 (W 0).count_pos.le
    (W 0).exteriorRadius_pos (W 0).exteriorRadius_lt (rate := (W 0).rate) (bd := (W 0).bound)
  let M := mounting V P₀ charts copy hf H assigned hτ front data dates
  refine ⟨M, fun _ => rfl, defaultAdmission V P₀ charts copy hf H assigned hτ front data dates, ?_⟩
  intro s hs
  let X := installed V P₀ charts copy hf H assigned hτ s hs (data s hs)
  exact ⟨X.stage.narrowness, X.stage.bandBudget⟩

end QG.Scalar.Integration
