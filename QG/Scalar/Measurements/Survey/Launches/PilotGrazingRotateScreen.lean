import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! Rotation covariance of the pointwise Cartesian screen projection. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Geometry QG.Scalar.Binding.PressureFillingGateCovariance

open private componentRotation_adjoint fibrePair fibrePair_mulVec screen_ext from
  QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
open private radialMeshFibreProjection_inner from QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

set_option autoImplicit false

/-- The rotated screen projection agrees with rotation of the original projection. -/
theorem pilotGrazingRotateScreen (U : Space3 ≃ₗᵢ[ℝ] Space3) {k : Space3} (hk : k ≠ 0) (w : Fibre) :
    radialMeshFibreProjection (U k) ((componentRotation U).mulVec w) =
      (componentRotation U).mulVec (radialMeshFibreProjection k w) := by
  have hUk : U k ≠ 0 := fun h => hk (U.injective (h.trans (map_zero U).symm))
  apply screen_ext hUk (radialMeshFibreProjection_screen _ _)
    (componentRotation_screen U (radialMeshFibreProjection_screen k w))
  intro v hv
  have hBack : Screen k ((componentRotation U.symm).mulVec v) := by
    simpa only [U.symm_apply_apply] using componentRotation_screen U.symm hv
  have hSelf (p : Space3) (a b : Fibre) :
      fibrePair (radialMeshFibreProjection p a) b = fibrePair a (radialMeshFibreProjection p b) :=
    radialMeshFibreProjection_inner p a b
  calc
    _ = fibrePair ((componentRotation U).mulVec w) v := by
      rw [hSelf, radialMeshFibreProjection_eq_of_screen hUk hv]
    _ = fibrePair w ((componentRotation U.symm).mulVec v) := by
      rw [fibrePair_mulVec, componentRotation_adjoint]
    _ = _ := by
      rw [fibrePair_mulVec (componentRotation U), componentRotation_adjoint,
        hSelf, radialMeshFibreProjection_eq_of_screen hk hBack]

end QG.Scalar.Measurements.Stations
