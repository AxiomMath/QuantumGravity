import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedSphere
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove
import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarRimProjectedGauge

/-! The mixed cut with just the first source compact.
The first displacement is held fixed at the rim in every radial integral. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond tangentBlock φr)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

/-- The shift part of the Komar integral at radius r, together with the
radial displacement paired with the lapse. -/
def stationProbeCurrent (D : Diamond e b z) (v : Source)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (r : ℝ) : ℝ :=
  let p (n : Angle) : FlatFaceRayPoint := ((0,r),n.val)
  let A (n : Angle) := X ((0,D.rim),n.val)
  let m := seedSphereShift D v.1
  ∫ n : Angle, r^2 / D.k (0,r) * (∑ i : Axis,
    (flatRicciCutDerivative (m i) (p n) - 2*m i (p n)/r) * (A n).2 i) +
      2/D.rim * (A n).1.2 * (r^2 * seedRicciLapse D v.1 (p n)) ∂solid

def stationProbeBlock (D : Diamond e b z) (u v : Source) (r : ℝ) : ℝ :=
  ∫ n : Angle, dot3 (seedSphereBlock D v.1 ((0,r),n.val))
    (tangentBlock D u.1 (0,D.rim) n.val) ∂solid

def stationProbeBlockJet (D : Diamond e b z) (u v : Source) (r : ℝ) : ℝ :=
  ∫ n : Angle, dot3 (seedSphereBlockJet D v.1 ((0,r),n.val))
    (tangentBlock D u.1 (0,D.rim) n.val) ∂solid

/-- The scalar part left by the radial lapse constraint, evaluated
using the smooth signed scalar representative E. -/
def stationProbeScalar (D : Diamond e b z) (E : FlatFaceRayPoint → ℝ)
    (r : ℝ) (n : Space3) : ℝ :=
  r^2 * φr D r * deriv (fun s => s * E ((0,s),n)) r

def stationProbeMoment (D : Diamond e b z) (E : FlatFaceRayPoint → ℝ)
    (X : FlatFaceRayPoint → FlatFaceRayPoint) (r : ℝ) : ℝ :=
  ∫ n : Angle, (X ((0,D.rim),n.val)).1.2 * stationProbeScalar D E r n.val ∂solid

end QG.Scalar.Laboratory
