import QG.Scalar.Fields.Flight.Instruments.FlightPilotRun

/-! The relative pilot level in the common entrance picture. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Stations
open QG.Scalar.Laboratory.NativePilotAdmission (firstPilotIndex)

set_option autoImplicit false

/-- The actual physical level divided by the common index-zero evolution. -/
def flightPilotLevel {c : Constants} {x : Realized c} {w : Field x} {l : ℝ} (z : Label)
    (A : Arm w l) (j : Fin A.P) (s : ℝ) : Unitary x.H x.H :=
  let E := (entrance w z l).trans (x.wait (l*A.start))
  (E.trans (A.U j (l*s))).trans (E.trans (A.U (firstPilotIndex A) (l*s))).symm

end QG.Scalar.Fields
