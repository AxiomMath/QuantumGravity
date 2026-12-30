import QG.Scalar.Integration.Shapes.RegisteredShapeCutColumns

/-! Transport elementary columns to a propositionally equal selected stage. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Witness QG.Boson QG.Approximation
open QG.Canonical
open QG.Canonical.BH.IdleLaw (Live)
open QG.Scalar.Records (refiningMesh)

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic
open PhysicalFillingOpening (HighLevel)
open PhysicalInstalledParityFilling (MountedLevel)
open PhysicalSelectedFilling (StageFilling)
open PhysicalSelectedParitySource (MountedColumns Selection parityWidth)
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

local notation "X₀" => (elementaryInputs c).witness
local notation "P" => (Z.selected.signed.family defaults charts copy hf).table.atKey key
local notation "k" => Z.selected.signed.tail.stage key.val.1

include hτ in
/-- The selected installation retains the original ordinary and partner axes when
its mesh, ports and filling parameters agree with those of the original mount. -/
theorem exists_cutColumns
    {d : Mesh key.val} {μ : Measure Mat3} {D : PartnerFrame.Data key.val μ} {H : Harmonics}
    {F₀ : Barrier} {R : PartnerPorts.Data X₀ H F₀ d D} {rate count ext C : ℝ} {bd : ℕ → ℝ}
    {hard : ℝ → completedHilbert.E} {i : ℕ}
    (hd : d = (P).d) (hμ : μ = (P).frame.μ) (hD : HEq D (P).partnerFrame)
    (hH : H = B.H) (hF : F₀ = barrier) (hR : HEq R (elementaryPorts F plan o hs hr (P).ports))
    (hi : i = k) (hRate : rate = (W k).rate) (hCount : count = (W k).count)
    (hExt : ext = (W k).exteriorRadius) (hBound : bd = (W k).bound)
    (hHard : hard = (Z.fixed k).hard) (hC : C = parityWidth (W k) (Z.selected.signed.design k))
    (L : OriginalLevels X₀ p d τ rate count ext bd)
    (U : OriginalMount p R τ C (refiningMesh i).rate count ext (fun n => Real.sqrt 2 * bd n) hard)
    (compression : ∀ j : HighLevel key.val, MountedLevel.FromCompression (L.level j) (U.level j)) :
    ∃ cols : MountedColumns Z defaults charts copy hf assigned key,
      HEq cols.bodyInputs.bodies.axis U.axes.axis ∧ HEq cols.bodyInputs.partner.axis U.axes.partner.axis := by
  subst d
  subst μ
  subst H
  subst F₀
  have hFrame : D = (P).partnerFrame := eq_of_heq hD
  subst D
  have hPorts : R = elementaryPorts F plan o hs hr (P).ports := eq_of_heq hR
  subst R
  subst i
  subst rate
  subst count
  subst ext
  subst bd
  subst hard
  subst C
  exact ⟨cutColumns F plan o hs hr Z defaults charts copy hf assigned hτ key L U compression,
    heq_of_eq (cutColumns_axis F plan o hs hr Z defaults charts copy hf assigned hτ key L U compression),
    heq_of_eq (cutColumns_partner_axis F plan o hs hr Z defaults charts copy hf assigned hτ key L U compression)⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
