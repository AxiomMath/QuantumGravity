import QG.Scalar.Measurements.Stations.Optics.StationOpticalRegistered

/-! Areal radius, conformal factor and the Hawking mass of a marked optical slice. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}

def stationOpticalRadius (e : Canonical.Background x) (z : Label)
    (F : QuotientPoint → QuotientPoint) (p : QuotientPoint) : ℝ :=
  singletonPsi e z (F p)^2 * (F p).2

def stationOpticalFactor (e : Canonical.Background x) (z : Label)
    (F : QuotientPoint → QuotientPoint) (p : QuotientPoint) : ℝ :=
  singletonLapse e z (F p)^2 * (fderiv ℝ F p (1,1)).1 * (fderiv ℝ F p (1,-1)).1

/-- r (1−|∇r|²) / 2 in the two signed null directions. -/
def stationOpticalMass (e : Canonical.Background x) (z : Label)
    (F : QuotientPoint → QuotientPoint) (p : QuotientPoint) : ℝ :=
  let r := stationOpticalRadius e z F
  let L := fderiv ℝ r p
  r p * (1 + L (1,1)*L (1,-1) / stationOpticalFactor e z F p) / 2

/-- Normalization of the two smooth remainders in the odd wave equation. -/
def stationOpticalEquation (e : Canonical.Background x) (z : Label) (ε : ℝ)
    (F : QuotientPoint → QuotientPoint) (u w : QuotientPoint → ℝ) : Prop :=
  ∀ p ∈ stationOpticalSquare ε, 0 < p.2 →
    let r := stationOpticalRadius e z F
    let E := stationOpticalFactor e z F p
    let L := fderiv ℝ r p
    (1+p.2^2*u p)/p.2^2 = E/(r p)^2 ∧
    w p = -(3*(E+L (1,1)*L (1,-1))/(r p)^2)

end QG.Scalar.Measurements.Stations
