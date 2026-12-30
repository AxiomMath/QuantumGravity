import QG.Scalar.Integration.Calibration.RegisteredNativeFractionStage
import QG.Scalar.Integration.Calibration.RegisteredThroatThreshold
import QG.Scalar.Integration.Operations.ScheduledPhysicalPolygon
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong

/-! Finalize the common floor only after the physical stage margins
hold. Every live block uses the selected tube and its full signed solve. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Integration
open ScalarModel ScalarModel.BH Canonical.BH.FractionSymbol
open QG.Scalar.Geometry

variable {J : ℝ} (a : Canonical.BH.Pair J) {s : Schedule} (N : ℕ)
local notation "σ" => Schedule.withPolygonFloor (withThroatThreshold a s) N

/-- Carry the actual bank and solve through the final choice of floor.
The stage uses only the fixed bandwidth at this dyad. -/
def registeredFloorStage {j : ℕ} (S : Stage s j) : Stage σ j where
  __ := S

theorem registeredFloorStage_valid {j : ℕ} (S : Stage s j) :
    (registeredFloorStage a N S).valid ↔ S.valid := Iff.rfl

theorem registeredFloorStage_modes {j : ℕ} (S : Stage s j)
    (hm : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes) :
    (registeredFloorStage a N S).modes = (nativeRadialMeshSpeciesCoordinates σ j).modes :=
  hm

theorem registeredFloorStage_project {j : ℕ} (S : Stage s j)
    (hp : S.project = nativeRadialPhysicalProject s j) :
    (registeredFloorStage a N S).project = nativeRadialPhysicalProject σ j :=
  hp

theorem registeredFloorStage_strong (S : ∀ j, Stage s j)
    (hp : ∀ j, (S j).project = nativeRadialPhysicalProject s j)
    (z : Amp) (hz : Amplitude z) :
    Tendsto (fun j => normAmp (scalar ((registeredFloorStage a N (S j)).project z) - scalar z))
      atTop (𝓝 0) :=
  stage_scalar_strong_of_native_action _ (j₀ := 0)
    (fun j _ _ _ => by rw [registeredFloorStage_project a N _ (hp j)]) hz

end QG.Scalar.Integration
