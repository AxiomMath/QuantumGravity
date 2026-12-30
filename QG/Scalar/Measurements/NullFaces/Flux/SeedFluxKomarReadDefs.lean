import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxKomarShiftCore
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereHarmonic

/-! The scalar coefficients of the Komar cut at the marked rim. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint radialMap)
open QG.Canonical.Null (Diamond φr φu)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label}

/-- The coefficient paired with the transverse displacement. -/
def seedFluxKomarReadA (D : Diamond e b z) (v : Source) (n : Space3) : ℝ :=
  let r := D.rim
  let a : QuotientPoint := (0,r)
  let p : FlatFaceRayPoint := (a,n)
  let V := D.V a
  let d := V/r
  let L := seedRicciLapse D v.1 p
  let w := seedRicciClock D v.1 p
  let ψ := v.2 (radialMap D.q a n)
  let m (i : Axis) (y : Space3) := seedSphereShift D v.1 i (a,y)
  2*V*L - 2*w + c.gamma*r^2*(φu D r - d*φr D r)*ψ + 2*flatFaceSphereDiv m n

/-- The coefficient paired with the radial displacement. -/
def seedFluxKomarReadB (D : Diamond e b z) (v : Source)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (n : Space3) : ℝ :=
  let r := D.rim
  let a : QuotientPoint := (0,r)
  let p : FlatFaceRayPoint := (a,n)
  let L := seedRicciLapse D v.1 p
  let ψ := v.2 (radialMap D.q a n)
  2*r*L - c.gamma*r^2*φr D r*ψ + 2*seedFluxKomarQ D X n/r

end QG.Scalar.Laboratory
