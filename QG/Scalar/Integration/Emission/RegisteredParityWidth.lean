import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityFeed

/-! The mounted feed keeps the original early width and the selected parity width. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.Null Canonical
open Canonical.BH.IdleLaw (Bodies Live)
open QG.Scalar.Microscopic.OpeningInactiveStore (ReleasedRead)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalSelectedFilling (StageFilling)
open QG.Scalar.Microscopic.PhysicalSelectedParitySource (Selection mountedInputs mountedInputs_early
  mounted_admission mounted_late parityWidth source_axes)
open QG.Scalar.Microscopic.PhysicalSelectedSource (Mounting)
open QG.Scalar.Microscopic.PhysicalStationaryLink (source)
open QG.Scalar.Microscopic.PhysicalStationaryOpening (EarlyRoundedDefaults)
open QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion (SameArmGram)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1400000

universe u

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : Canonical.BH.System w f J F}
    {a : Canonical.BH.Inputs B} {b : Radius} {p : Body.Calibration b}
    {incidents : IncidentCalibration.OnInputs a}
    {τ C₀ A q maxTime : ℝ} {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
    {available : ℕ → QG.Scalar.Microscopic.PhysicalStationaryOpening.StageDesign → ℕ → Prop}
    {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
    (Z : Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
    (defaults : EarlyRoundedDefaults Z.selected.signed.tail) {n : ℕ}
    (charts : QG.Scalar.Microscopic.PhysicalShapeDyads.Family B n) (copy : Fin n)
    (hf : charts.floor ≤ B.clock.s.floor)
    (M : Mounting Z.selected defaults charts copy hf incidents)
    [∀ s : Live B, IsSeparable (a.released.placement (r s.val.1)).labelMeasure]
    [∀ s : Live B, SFinite (a.released.placement (r s.val.1)).labelMeasure]
    (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

local notation "Fam" => Z.selected.signed.family defaults charts copy hf
local notation "floor" => Z.selected.signed.tail.floor
local notation "stage" => Z.selected.signed.tail.stage
local notation "design" => Z.selected.signed.design

/-- Both branches have the original parameter `τ`, the width of their mounted body,
and the pointwise width bound from the admission windows. -/
theorem mountedParityWidth
    (early : ∀ (s : Live B) (hs : s.val.1 < floor),
      (M.earlyBodies s hs).bodies.τ = τ ∧ (M.earlyBodies s hs).bodies.C = C₀)
    (hEarly : ∀ s : Live B, s.val.1 < floor →
      let G₀ := source reads (QG.Scalar.Microscopic.PhysicalSelectedSource.mountedInputs Z.selected defaults charts copy hf M) s
      Windows s.val G₀.bodies.C ∧ SameArmGram Fam s G₀ ∧
        ∀ m, m ≤ ((Fam).table.atKey s).initial → IdleLaw.threshold s.val < IdleLaw.mass s.val m →
          QG.Scalar.Microscopic.LargeBodyReads.Separation s.val (IdleLaw.mass s.val m) G₀.bodies.C)
    (s : Live B) :
    let G := source reads (mountedInputs Z defaults charts copy hf M)
    (G s).bodies.τ = τ ∧
      (G s).bodies.C = (if floor ≤ s.val.1 then parityWidth (W (stage s.val.1)) (design (stage s.val.1)) else C₀) ∧
      (G s).bodies.C ≤ r s.val.1 ^ (1 / 10 : ℝ) := by
  intro G
  have bound : (G s).bodies.C ≤ r s.val.1 ^ (1 / 10 : ℝ) :=
    ((mounted_admission Z defaults charts copy hf M reads hEarly s).2.1).bodyBound
  by_cases hs : floor ≤ s.val.1
  · rw [ite_eq_left hs]
    have hBodies := (source_axes Z defaults charts copy hf M reads s hs).1
    exact ⟨congrArg (fun V : Bodies p ((Fam).table.atKey s) => V.τ) hBodies,
      (mounted_late Z defaults charts copy hf M reads s hs).1, bound⟩
  · rw [ite_eq_right hs]
    have hlt := Nat.lt_of_not_ge hs
    have hBodies : (G s).bodies = (M.earlyBodies s hlt).bodies := by
      change (mountedInputs Z defaults charts copy hf M s).bodies = _
      rw [mountedInputs_early Z defaults charts copy hf M s hlt]
      simp only [QG.Scalar.Microscopic.PhysicalSelectedSource.mountedInputs, dite_eq_right hs, QG.Scalar.Microscopic.PhysicalSelectedFeed.mount]
    exact ⟨(congrArg (fun V => V.τ) hBodies).trans (early s hlt).1,
      (congrArg (fun V => V.C) hBodies).trans (early s hlt).2, bound⟩

end QG.Scalar.Integration
