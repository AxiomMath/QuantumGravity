import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead

/-! The affine trace of a chosen signed extension. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}
  {P : SeedDiamondRawInputs e z τ b} {hχ : Completion χ} {hz : Seed c χ θ z} {h : Source}

def SeedMasterMove.read (V : SeedMasterMove P hχ hz h) (H : Harmonics) : Profile :=
  let D := P.realize hχ hz
  let v := movePoints D.g D.field h V.ξ
  seedPhysicalAffineRead D H h v (seedTraceRawEven P V.K V.E H)

end QG.Scalar.Laboratory
