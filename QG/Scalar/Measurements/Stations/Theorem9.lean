import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSlab
import QG.Scalar.Measurements.Stations.StationMeasuredInputs
import QG.Scalar.Measurements.Stations.StationNetworksOnSlab
import QG.Scalar.Measurements.Stations.StationSchedule

/-! Theorem 9 · One physical network on the measured registration, retaining the vacuum,
the positive inverses, the apparatus and the survey. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.Shares Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory (JointPrice)
open Canonical.Null Canonical.MarkRead

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

/-- The measured registration can be replaced by the cut and operating data. Both Ward
comparisons hold on this very slab. -/
theorem stationRegisteredNetworks {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    (upper : PathUpperCore (D.final F p o))
    (einstein : Canonical.EinsteinLimit (D.field F p o) (D.background F p o) D.S)
    {τ : ℝ} (hτ : 0 < τ) :
    StationNetworkFamily (D.field F p o) (D.background F p o) D.S hτ :=
  stationNetworksOnSlab D F p o orders low marks upper einstein hτ
    (flight_frame_ward_on_slab D F p o hτ)

/-- Fix one registration with the two momentum probes of the
laboratory and its original signed background and tangent. -/
def stationRegistration (c : Constants) : QG.Scalar.Measurements.Laboratory.Registration c :=
  (stationMeasuredInputs c).choose

/-- The full family remains available at every positive delay on
the same measured field and factors, before selecting any network. -/
theorem stationRegistration_networks (c : Constants) :
    let r := stationRegistration c
    let e := r.D.background r.F r.p r.o
    ∃ (P₁ P₂ : ℕ → JointPrice) (lab : QG.Scalar.Measurements.Laboratory.ElementaryPlan c P₁ P₂),
      Canonical.EinsteinLimit r.field e r.D.S ∧ Canonical.Radiation r.field e ∧
      QG.Scalar.Integration.Marked.MeasuredLaboratory r lab ∧ RegisteredProductOrders r.F ∧
      ∀ {τ : ℝ} (hτ : 0 < τ), StationNetworkFamily r.field e r.D.S hτ := by
  intro r e
  obtain ⟨P₁,P₂,lab,einstein,radiation,measured,product,orders,low,upper,marks⟩ :=
    (stationMeasuredInputs c).choose_spec
  exact ⟨P₁,P₂,lab,einstein,radiation,measured,product,
    fun hτ => stationRegisteredNetworks r.D r.F r.p r.o orders low marks upper einstein hτ⟩

/-- Use the registered positive time for the common delay. Make
one selection of the prior and the whole network per active design. -/
def stationSchedule (c : Constants) :
    let r := stationRegistration c
    StationSchedule r.field (r.D.background r.F r.p r.o) r.D.S := by
  intro r
  apply Classical.choice
  obtain ⟨_,_,_,_,_,_,_,families⟩ := stationRegistration_networks c
  have hRadius : (r.D.background r.F r.p r.o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← r.D.base]
    exact r.D.radius.le.trans (r.D.A.subset.trans r.D.A.gradient.subset)
  exact (families r.D.e.positive.2.2.1).schedule (solveEinsteinFlow c).base r.D.lift_eq hRadius

/-- The canonical boundary conclusion on the selected field. -/
theorem boundaryOnRegistration (c : Constants) :
    let r := stationRegistration c
    Canonical.Boundary r.field (r.D.background r.F r.p r.o) r.D.S :=
  (stationSchedule c).pilot.boundary

/-- Theorem 9 at arbitrary positive G and ℏ. -/
theorem theorem9 (c : Constants) :
    ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
      Canonical.Boundary w e S := by
  let r := stationRegistration c
  exact ⟨r.x,r.field,r.D.background r.F r.p r.o,r.D.S,boundaryOnRegistration c⟩

end QG.Scalar.Measurements.Stations
