import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimMomentum
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxLowWronskian
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxShear

/-! Mixed endpoint on a scalar harmonic, including its polar copy when present. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond rawEven polarB)
open QG.Scalar.Barriers (modes)
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- The first field is pure displacement near the rim. Pair its two
coefficients with the momentum minus the orbit pairing of the second. -/
def stationProbeEven (D : Diamond e b z) (v : Source)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (j : ModeIndex) : ℝ :=
  let R := D.rim
  let t := ![seedPolarLieY modes j X (0,R),seedPolarLieAlpha modes j X (0,R)]
  dot2 t (seedProjectedMomentum D modes j v R -
    (polarB D (angular j) R).transpose.mulVec (rawEven D modes v j R))

/-- The affine representative in action units, composed with the areal radius. -/
def stationProbeAction (D : Diamond e b z) (F : Profile) (j : ModeIndex) (r : ℝ) : ℝ :=
  Real.sqrt c.hbar * F j (D.affine r)

def stationProbeSkew (D : Diamond e b z) (F G : Profile) (j : ModeIndex) : ℝ :=
  ∫ r in Ioc 0 D.rim, stationFluxLowSkew (stationProbeAction D F j) (stationProbeAction D G j) r

end QG.Scalar.Laboratory
