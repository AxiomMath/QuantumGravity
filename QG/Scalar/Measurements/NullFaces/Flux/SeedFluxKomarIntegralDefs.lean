import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockSphere

/-! The geometric Komar rim integrand before sphere integration by parts. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint radialMap)
open QG.Canonical.Null (Diamond φr φu)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- The areal-rim Komar integrand in the original Bondi ray variables. -/
def seedFluxKomarRim (D : Diamond e b z) (v : Source)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (n : Space3) : ℝ :=
  let r := D.rim
  let a : QuotientPoint := (0,r)
  let p : FlatFaceRayPoint := (a,n)
  let V := D.V a
  let d := V/r
  let L := seedRicciLapse D v.1 p
  let w := seedRicciClock D v.1 p
  let ψ := v.2 (radialMap D.q a n)
  let m (i : Axis) (y : Space3) := seedSphereShift D v.1 i (a,y)
  let α (y : Space3) := (X (a,y)).1.1
  let β := (X p).1.2
  α n * (2*V*L - 2*w + c.gamma*r^2*(φu D r-d*φr D r)*ψ + flatFaceSphereDiv m n) +
    β * (2*r*L-c.gamma*r^2*φr D r*ψ) -
    (∑ i : Axis, m i n * flatFaceSpherePartial α i n) +
    (r^2 / D.k a) * (∑ i : Axis,
      (flatRicciCutDerivative (seedSphereShift D v.1 i) p - 2*m i n/r) * (X p).2 i)

end QG.Scalar.Laboratory
