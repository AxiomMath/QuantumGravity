import QG.Scalar.Measurements.Stations.Theorem9
import QG.Scalar.Measurements.Stations.StationMeasuredSurvey

/-! Theorem 10 · The survey uses the registered prior, instruments and occupied states of
the boundary construction. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson QG.Approximation QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

/-- The canonical pilot on the field and schedule of Theorem 9. -/
theorem pilotOnRegistration (c : Constants) :
    let r := stationRegistration c
    Canonical.Pilot r.field (r.D.background r.F r.p r.o) r.D.S :=
  (stationSchedule c).pilot

/-- Theorem 10 at arbitrary positive G and ℏ. -/
theorem theorem10 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.Pilot w e S := by
  let r := stationRegistration c
  exact ⟨r.x,r.field,r.D.background r.F r.p r.o,r.D.S,pilotOnRegistration c⟩

/-- The three G readings and the signed gain use the measured
laboratory of the same registration on every selected network. -/
theorem measuredSurveyOnRegistration (c : Constants) :
    let A := stationSchedule c
    ∀ χ a b η (h : A.active χ a b η),
      let Y := A.selected χ a b η h
      StationMeasuredSurvey Y.U calibrationInner calibrationOuter calibrationScalar
        calibrationTensor := by
  intro A χ a b η h Y
  obtain ⟨_,_,_,_,_,lab,_,_⟩ := stationRegistration_networks c
  exact Y.levels.measured lab.measured lab.tensor calibration_data

/-- A single realization and factor assignment for the eight conclusions
of Volumes II and III through the pilot. -/
theorem theorems_three_to_ten (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (f : Factors x) (e : Canonical.Background x)
      (S : History → Tangent),
      ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
      Canonical.EinsteinLimit w e S ∧ Canonical.Radiation w e ∧
      Canonical.RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
      Canonical.ScatteringWith true w f ∧ Canonical.RadialGroup.RadialEnds f ∧
      Canonical.ExtraRotation.Principal f ∧ Canonical.Laboratory w ∧ MeasuredG w c.G ∧
      Canonical.signedTensor w ∧ Canonical.Entanglement w c.G ∧ Canonical.AreaSlope w e c.G ∧
      Canonical.Boundary w e S ∧ Canonical.Pilot w e S := by
  let r := stationRegistration c
  obtain ⟨_,_,_,einstein,radiation,lab,_,_⟩ := stationRegistration_networks c
  have pilot := pilotOnRegistration c
  exact ⟨r.x,r.field,r.factors,r.D.background r.F r.p r.o,r.D.S,
    lab.newton.scalar,lab.newton.assigned,lab.newton.bounds,einstein,radiation,
    lab.selected,lab.scattering,lab.book,lab.ends,lab.principal,lab.laboratory,lab.measured,
    lab.tensor,lab.newton.entangled,lab.area,pilot.boundary,pilot⟩

end QG.Scalar.Measurements.Stations
