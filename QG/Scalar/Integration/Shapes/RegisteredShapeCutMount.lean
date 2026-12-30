import QG.Scalar.Integration.Shapes.RegisteredShapeOriginalMount
import QG.Scalar.Integration.Shapes.RegisteredShapeElementaryWalk
import QG.Scalar.Integration.Shapes.RegisteredShapeCutLevels

/-! Retain the chosen original mount at the restricted chart. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.ScalarModel.Null
open QG.Canonical QG.Witness QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalFillingOpening (HighLevel)
open QG.Scalar.Microscopic.PhysicalInstalledStoredFrame (mass_pos)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {ρ : ℝ} (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X" => ChartRestriction.cut (finalCut F plan o) hs hr
local notation "X₀" => (elementaryInputs c).witness

variable {H : Harmonics} {barrier : Barrier} {s : IdleLaw.Setting} {d : Mesh s}
    {μ : Measure Mat3} {D : PartnerFrame.Data s μ} {b : Radius} {p : Body.Calibration b}
    {τ C : ℝ}

private def cutMountAxes (W : OriginalAxes X₀ H p d D τ C) :
    OriginalAxes X H p d D τ C := by
  let large (j : ℕ) (hj : 0 < j) (hh : threshold s < mass s j) :
      BodyPlacement.Large X p s d.partner (mass s j) τ C (W.axis j) :=
    { W.large j hj hh with }
  let partner : PartnerBody.Data X p d D τ C W.axis large :=
    { W.partner with }
  exact { W with large := large, partner := partner }

variable {rate count ext : ℝ} {bound : ℕ → ℝ} {hard : ℝ → completedHilbert.E}
    (P : PartnerPorts.Data (ChartRestriction.cut (finalCut F plan o) hs hr) H barrier d D)
    (U : OriginalMount p (elementaryPorts F plan o hs hr P) τ C rate count ext bound hard)

/-- Copy the ordinary body, partner frame and chosen levels to the cut carrier. -/
def cutMount : OriginalMount p P τ C rate count ext bound hard :=
  { U with
    axes := cutMountAxes F plan o hs hr U.axes
    level := fun i => cutMountedLevel F plan o hs hr (U.level i)
    filling := fun i => (U.filling i).trans
      (funext fun k => (cutMountedLevel_vector F plan o hs hr (U.level i) k).symm)
    wave := fun i a => by
      have hEnvelope :
          rawStoredEnvelope (τ := τ) P U.ports U.design (mass_pos i) a.2.2 =
            rawStoredEnvelope (τ := τ) (elementaryPorts F plan o hs hr P) U.ports U.design
              (mass_pos i) a.2.2 := by
        unfold rawStoredEnvelope
        rfl
      rw [hEnvelope]
      exact U.wave i a }

theorem cutMount_axis : (cutMount F plan o hs hr P U).axes.axis = U.axes.axis :=
  rfl

theorem cutMount_partner_axis : (cutMount F plan o hs hr P U).axes.partner.axis = U.axes.partner.axis :=
  rfl

theorem cutMount_level (i : HighLevel s) :
    (cutMount F plan o hs hr P U).level i = cutMountedLevel F plan o hs hr (U.level i) :=
  rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
