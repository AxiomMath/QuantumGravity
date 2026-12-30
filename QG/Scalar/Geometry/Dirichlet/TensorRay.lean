import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Canonical.CarrierLabels

/-! The spatial tensor and scalar fields of an affine free-data ray. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option synthInstance.maxSize 2048

/-- Reconstruct the affine direction in the original real spatial fields,
using the same normalization as the canonical labels. -/
theorem freeData_affine {c : Constants} {y : Amp} (hy : X 2 y) (z : Label) (t : ℝ) :
    Energy.data (y + t • energyData c z) =
      ⟨fun i j => (Energy.data y).q i j + t • (fields z).q i j,
        (Energy.data y).phi + t • (fields z).phi,
        fun i j => (Energy.data y).p i j + t • (fields z).p i j,
        (Energy.data y).pi + t • (fields z).pi⟩ := by
  let v := energyData c z
  have hv : X 2 v := CarrierLabels.smoothLabels c z 2
  have hs : X 2 (y + t • v) := x_add hy (x_smul t hv)
  have hq (i : Component) : position (y + t • v) i = position y i + t • position v i := by
    funext x
    rw [← positionEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hv),
      coordinates_smul t hv, map_add, map_smul, positionEvaluation_eq le_rfl hy,
      positionEvaluation_eq le_rfl hv]
    rfl
  have hp (i : Component) : velocity (y + t • v) i = velocity y i + t • velocity v i := by
    funext x
    rw [← velocityEvaluation_eq le_rfl hs, coordinates_add hy (x_smul t hv),
      coordinates_smul t hv, map_add, map_smul, velocityEvaluation_eq le_rfl hy,
      velocityEvaluation_eq le_rfl hv]
    rfl
  have he : Energy.data v = fields z := Energy.data_energyData c z
  rw [← he]
  simp only [Energy.data, hq, hp, v]

end QG.Scalar.Geometry.Dirichlet
