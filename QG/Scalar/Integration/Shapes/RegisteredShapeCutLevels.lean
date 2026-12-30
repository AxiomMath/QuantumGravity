import QG.Scalar.Integration.Placement.RegisteredCutFilling
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalParityFillingInstall

/-! Keep the original stationary and mounted level data after chart restriction. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Witness QG.Boson QG.Approximation
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalStationaryLevelFilling (Level)
open QG.Scalar.Microscopic.PhysicalInstalledParityFilling (MountedLevel)
open private levelAtCut from QG.Scalar.Integration.Placement.RegisteredCutFilling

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

variable {b : Radius} {p : Body.Calibration b} {massValue τ rate count ext : ℝ}
  {bound : ℕ → ℝ} {d : ℕ}

/-- The stationary shell and primary marker at the restricted cut. -/
def cutLevel (L : Level (x := X₀) p massValue τ rate count ext bound d) :
    Level (x := X) p massValue τ rate count ext bound d :=
  levelAtCut F plan o hs hr L

theorem cutLevel_column (L : Level (x := X₀) p massValue τ rate count ext bound d) (k : Fin d) :
    (cutLevel F plan o hs hr L).column k = L.column k :=
  rfl

/-- Retype the chosen compressed level, parity phase and secondary marker together. -/
def cutMountedLevel (V : MountedLevel (x := X₀) p massValue τ rate count ext bound d) :
    MountedLevel (x := X) p massValue τ rate count ext bound d :=
  { V with
    compressed := cutLevel F plan o hs hr V.compressed
    room := { V.room with }
    secondary := { V.secondary with } }

theorem cutMountedLevel_vector
    (V : MountedLevel (x := X₀) p massValue τ rate count ext bound d) (k : Fin d) :
    (cutMountedLevel F plan o hs hr V).vector k = V.vector k :=
  rfl

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
