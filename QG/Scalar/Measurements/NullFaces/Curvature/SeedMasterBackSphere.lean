import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciDoubleDivergence
import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciScalarDivergence

/-! The unweighted harmonic components on the rotated stereographic chart. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex sphereGradient sphereHess oddCurl oddHarmonic)
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open private stereo stereoTangent from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false

/-- The scalar harmonic pulled back to the angular chart. -/
def seedMasterSphereScalar (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (p : Four) : ℝ :=
  H.atMode j (O (stereo p))

/-- The physical angular covector without the shift amplitude or areal factor. -/
def seedMasterSphereVector (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) (i : Index) (p : Four) : ℝ :=
  ⟪O (stereoTangent i p),
    (if j.type = .odd then oddCurl (H.atMode j) else sphereGradient (H.atMode j)) (O (stereo p))⟫_ℝ

/-- The Cartesian screen tensor without the shear amplitude. -/
def seedMasterSphereBlock (H : Harmonics) (j : ModeIndex) (n : Space3) : Mat3 :=
  if j.type = .odd then oddHarmonic (H.atMode j) n
  else (2 : ℝ) • sphereHess (H.atMode j) n

/-- The covariant screen components on the rotated coordinate tangents.
The entries 22 and 23 are the two independent screen functions. -/
def seedMasterSphereTensor (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) : Index → Index → Four → ℝ :=
  flatRicciTensorChart O (seedMasterSphereBlock H j)

end QG.Scalar.Laboratory
