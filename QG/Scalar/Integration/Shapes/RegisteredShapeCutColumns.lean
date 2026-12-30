import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedParityFeed
import QG.Scalar.Integration.Shapes.RegisteredShapeMountedColumns
import QG.Scalar.Integration.Shapes.RegisteredShapeCutMount
import QG.Scalar.Integration.Shapes.RegisteredShapeCutCompression

/-! Install the original compressed columns on the selected opening of the cut. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness QG.Boson QG.Approximation
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Records (refiningMesh)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledParityFilling (MountedLevel)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedBodyWidth (filling_le_half_width width_gt_ports)
open PhysicalSelectedParitySource (MountedColumns OriginalMesh ParityMesh Selection parityWidth)
open PhysicalStationaryOpening (EarlyRoundedDefaults StageDesign)
open QG.Scalar.Evaporation.TerminalSignedTable (StageTests)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
  (o : OperatingData completedHilbert) {ρ : ℝ}
  (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

variable {w : Field (ChartRestriction.cut (finalCut F plan o) hs hr)}
  {f : Factors (ChartRestriction.cut (finalCut F plan o) hs hr)}
  {J : ℝ} {barrier : Barrier} {B : Canonical.BH.System w f J barrier}
  {b : Radius} {p : Body.Calibration b} {τ A q maxTime : ℝ}
  {δ : ℕ → ℝ} {hmesh : mesh B.clock.s} {ready : ℕ → ℕ → Prop}
  {available : ℕ → StageDesign → ℕ → Prop}
  {W : ∀ k, StageFilling B p τ k} {tests : StageTests.{u} B available} {hmax₀ : 0 < maxTime}
  (Z : Selection (A := A) (q := q) (δ := δ) (hmesh := hmesh) (ready := ready) W tests hmax₀)
  (defaults : EarlyRoundedDefaults Z.selected.signed.tail) {copies : ℕ}
  (charts : PhysicalShapeDyads.Family B copies) (copy : Fin copies)
  (hf : charts.floor ≤ B.clock.s.floor)
  (assigned : Assigned (ChartRestriction.cut (finalCut F plan o) hs hr) f)
  (hτ : τ ∈ Set.Ioc 0 (1 / 2048)) (key : Live B)

variable
  (L : OriginalLevels (elementaryInputs c).witness p
    ((Z.selected.signed.family defaults charts copy hf).table.atKey key).d τ
    (W (Z.selected.signed.tail.stage key.val.1)).rate
    (W (Z.selected.signed.tail.stage key.val.1)).count
    (W (Z.selected.signed.tail.stage key.val.1)).exteriorRadius
    (W (Z.selected.signed.tail.stage key.val.1)).bound)
  (U : OriginalMount p
    (elementaryPorts F plan o hs hr ((Z.selected.signed.family defaults charts copy hf).table.atKey key).ports)
    τ (parityWidth (W (Z.selected.signed.tail.stage key.val.1))
      (Z.selected.signed.design (Z.selected.signed.tail.stage key.val.1)))
    (refiningMesh (Z.selected.signed.tail.stage key.val.1)).rate
    (W (Z.selected.signed.tail.stage key.val.1)).count
    (W (Z.selected.signed.tail.stage key.val.1)).exteriorRadius
    (fun n => Real.sqrt 2 * (W (Z.selected.signed.tail.stage key.val.1)).bound n)
    (Z.fixed (Z.selected.signed.tail.stage key.val.1)).hard)
  (compression : ∀ i : HighLevel key.val, MountedLevel.FromCompression (L.level i) (U.level i))

local notation "P" => (Z.selected.signed.family defaults charts copy hf).table.atKey key
local notation "k" => Z.selected.signed.tail.stage key.val.1
local notation "D" => Z.selected.signed.design k
local notation "V" => cutMount F plan o hs hr (P).ports U

/-- The selected opening uses the original levels, compressions and hard family. -/
def cutColumns : MountedColumns Z defaults charts copy hf assigned key := by
  let original : OriginalMesh (W k) D P :=
    L.atCut F plan o hs hr P (filling_le_half_width k D (W k).count)
  have range : 1 < parityWidth (W k) D ∧ τ ∈ Set.Ioc 0 (1 / 2048) :=
    ⟨(by norm_num : (1 : ℝ) < 392).trans (width_gt_ports k D ((W k).count + 3)), hτ⟩
  exact {
    original := original
    filling := OriginalMount.mesh P V range
    compression := fun i => cut_fromCompression F plan o hs hr (L.level i) (U.level i) (compression i)
    range := range
    placed := OriginalMount.installed P V assigned range }

local notation "C" => cutColumns F plan o hs hr Z defaults charts copy hf assigned hτ key L U compression

theorem cutColumns_axis : (C).bodyInputs.bodies.axis = U.axes.axis :=
  (OriginalMount.installed_axis P V assigned (C).range).trans (cutMount_axis F plan o hs hr (P).ports U)

theorem cutColumns_partner_axis : (C).bodyInputs.partner.axis = U.axes.partner.axis :=
  (OriginalMount.installed_partner P V assigned (C).range).trans
    (cutMount_partner_axis F plan o hs hr (P).ports U)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
