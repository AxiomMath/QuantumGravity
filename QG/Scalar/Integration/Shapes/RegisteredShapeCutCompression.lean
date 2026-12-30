import QG.Scalar.Integration.Shapes.RegisteredShapeCutLevels

/-! Transport the same compression and marker witnesses to the restricted cut. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Witness QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalStationaryLevelFilling (Level)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel)
open QG.Scalar.Microscopic.PhysicalFillingParityRank (Compression)
open QG.Scalar.Microscopic.PhysicalDoubleMarkerMount (Room)
open QG.Scalar.Microscopic.PhysicalSecondaryMarker (Triple)
open QG.Canonical.BodyPlacement (nearestScale)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {axes : WeightedAxes} {m : ℕ → ℕ}
  (F : FactorFamily (elementaryBoundary c)) (plan : CutPlan F.finalLaws axes m)
  (o : OperatingData completedHilbert) {ρ : ℝ}
  (hs : 0 < ρ) (hr : ρ ≤ (finalCut F plan o).Q.cutoff.chart.radius)

local notation "X₀" => (elementaryInputs c).witness
local notation "X" => ChartRestriction.cut (finalCut F plan o) hs hr

variable {b : Radius} {p : Body.Calibration b} {τ rate rate' count ext : ℝ}
  {bound : ℕ → ℝ} {s : IdleLaw.Setting} {D : Mesh s} {i : ℕ}

/-- The mounted cut level retains the original compression and both markers. -/
theorem cut_fromCompression
    (L : Level (x := X₀) p (mass s i) τ rate count ext bound (dimension D i))
    (V : MountedLevel (x := X₀) p (mass s i) τ rate' count ext
      (fun n => Real.sqrt 2 * bound n) (dimension D i))
    (h : MountedLevel.FromCompression (D := D) (i := i) L V) :
    MountedLevel.FromCompression (D := D) (i := i) (cutLevel F plan o hs hr L)
      (cutMountedLevel F plan o hs hr V) := by
  obtain ⟨C, hm, hMesh, hRank, hDim, hBound, R, S, rfl⟩ := h
  let C' : Compression (cutLevel F plan o hs hr L).input.shell := { C with }
  let R' : Room (C'.toLevel hm hMesh hRank hDim hBound).input := { R with }
  let S' : Triple X (nearestScale (mass s i)) τ := { S with }
  exact ⟨C', hm, hMesh, hRank, hDim, hBound, R', S', rfl⟩

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
