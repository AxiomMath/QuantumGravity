import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackRadialSetup

/-! The two separated coefficients in the mixed time-angular Einstein row. -/

noncomputable section

open QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint ModeIndex angular)
open QG.Canonical.Null (Diamond)

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private radialSliceDeriv angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
local notation "R" => radialSliceDeriv
local notation "T" => angularSliceDeriv

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

def timeAngularVector (v : SeedMasterAmplitude) (D : Diamond e b z) (j : ModeIndex)
    (a : QuotientPoint) : ℝ :=
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q * (D.V q / q.2)
  let r := a.2
  let k := K a
  let d := E a / k
  let U := v.chartShift
  let C := v.chartShear
  (2*T U a/r - R (T U) a)/(2*k) + T K a*R U a/(2*k^2) -
    (R E a + T K a + d*(k/r - R K a))/(k^2*r)*U a +
    ((if j.type = .odd then 4*angular j else 0)*U a -
      4*(angular j-2)*(T C a + d*(R C a - 2*C a/r)))/(8*r^2)

def timeAngularScalar (v : SeedMasterAmplitude) (D : Diamond e b z) (a : QuotientPoint) : ℝ :=
  let K (q : QuotientPoint) := -D.k q
  let E (q : QuotientPoint) := D.k q * (D.V q / q.2)
  let r := a.2
  let k := K a
  (R (v.chartTime D) a - T (v.chartLapse D) a)/(2*k) +
    (R E a + T K a + 2*E a/r)/(2*k^2)*v.chartLapse D a -
    c.gamma/2*(T D.φ a + E a/k*R D.φ a)*v.scalar a

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
