import QG.Scalar.Measurements.Stations.StationFittedFaces
import QG.Scalar.Measurements.Stations.StationMeasuredInputs
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFamily

/-! Fitted optical faces from the measured Einstein limit on a common slab. -/

noncomputable section
open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.BH ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations Canonical.MarkRead
open Witness Boson Fields QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration QG.Scalar.Geometry
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Laboratory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {χ : Test} {τ : ℝ}

/-- Recover the opening test from the measured moves on the registered slab. -/
theorem stationFittedOnSlab {r₀ cap horizon : ℝ}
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
    (hχ : Completion χ)
    (hτ : 0 < τ) :
    let w := D.field F p o
    let e := D.background F p o
    let hF : PilotBounds (solveEinsteinFlow c) e D.S :=
      ⟨D.pilot.size,D.pilot.time,D.pilot.singletons,D.pilot.intervals,D.pilot.hessian⟩
    ∃ U : Geometry.Optical.Annulus e hχ τ, StationFittedChoices w U hF D.linearizes hτ := by
  intro w e hF
  refine stationFittedOfOpening D F p o orders low marks upper hχ ?_ hτ
  intro K hK hSpan hSmall ε hε
  exact opening_rms_of_moves D F p o (fun U good => (einstein.1.2 U good).1)
    (stationEntrance_seedDirections χ) K hK hSpan hSmall hε

/-- The measured laboratory has fitted optical choices for each completed test. -/
theorem stationMeasuredFaces (c : Constants) :
    ∃ (r : QG.Scalar.Measurements.Laboratory.Registration c) (P₁ P₂ : ℕ → JointPrice)
        (lab : QG.Scalar.Measurements.Laboratory.ElementaryPlan c P₁ P₂),
      let e := r.D.background r.F r.p r.o
      let hF : PilotBounds (solveEinsteinFlow c) e r.D.S :=
        ⟨r.D.pilot.size,r.D.pilot.time,r.D.pilot.singletons,r.D.pilot.intervals,r.D.pilot.hessian⟩
      Canonical.EinsteinLimit r.field e r.D.S ∧ Canonical.Radiation r.field e ∧
      QG.Scalar.Integration.Marked.MeasuredLaboratory r lab ∧ RegisteredProductOrders r.F ∧
      ∀ (χ : Test) (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ),
        ∃ U : Geometry.Optical.Annulus e hχ τ, StationFittedChoices r.field U hF r.D.linearizes hτ := by
  obtain ⟨r, P₁, P₂, lab, einstein, radiation, measured, product, orders, low, upper, marks⟩ :=
    stationMeasuredInputs c
  refine ⟨r, P₁, P₂, lab, einstein, radiation, measured, product, ?_⟩
  intro χ hχ τ hτ
  exact stationFittedOnSlab r.D r.F r.p r.o orders low marks upper einstein hχ hτ

end QG.Scalar.Measurements.Stations
