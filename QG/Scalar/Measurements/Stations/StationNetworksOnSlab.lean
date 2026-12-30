import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEstimates

/-! Install the surveyed family on the supplied cut, with its original
plans, operators and tangent. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.Shares Canonical.Null Canonical.MarkRead
open Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

/-- Combine the fitted choices from the measured moves with both
time estimates of the same Einstein flow on the slab. -/
theorem stationNetworksOnSlab {c : Constants} {r₀ cap horizon : ℝ}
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
    {τ : ℝ} (hτ : 0 < τ) (ward : StationWardEstimates (D.background F p o) τ) :
    StationNetworkFamily (D.field F p o) (D.background F p o) D.S hτ := by
  have hRadius : (D.background F p o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  have bounds : PilotBounds (solveEinsteinFlow c) (D.background F p o) D.S :=
    ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩
  have signed : SignedGreen (solveEinsteinFlow c) (D.background F p o) D.greenBound :=
    D.green _ rfl rfl le_rfl le_rfl le_rfl
  exact stationNetworks_of_ward (D.field F p o) bounds D.linearizes hτ D.lift_eq hRadius
    D.flow signed (lateShear c) completedSectors whiteBasis rfl
    (fun _ hχ => stationFittedOnSlab D F p o orders low marks upper einstein hχ hτ) ward
    (flight_frame_time_estimates (solveEinsteinFlow c) hτ D.flow D.lift_eq hRadius)

end QG.Scalar.Measurements.Stations
