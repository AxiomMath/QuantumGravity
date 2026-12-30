import QG.Scalar.Fields.Flight.Instruments.FlightFaces
import QG.Scalar.Fields.Flight.Optics.FlightProbeTrace

/-! The compact-source and completed real trace tests on the registered development. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson Witness QG.Scalar.Laboratory QG.Approximation QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry (solveEinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {χ : Test} {hχ : Completion χ} {τ b C δ : ℝ} {u : Param}
    {B : SeedBox (D.background F p o) hχ b τ u}

/-- The remaining real trace premise of StationFaceChoices follows
directly from the small box comparison at the installation cap. -/
theorem flight_registered_trace (hτ : 0 < τ) (R : StationProbeBox B δ)
    (hδ : δ ≤ min (D.background F p o).small ((D.background F p o).time/τ))
    (hC : B.C ≤ C) (h : ∀ θ hθ, (R.family θ hθ).comparison C) :
    ∀ θ hθ, ∃ K ≥ (0:ℝ), ∃ (j : ℕ) (N : Submodule ℝ FaceOneBody),
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K j ∧
        ∀ J : StationCompactSource (B.D θ),
          let W := R.family θ hθ
          faceOneBodyOfAmp (W.incident J) (W.incident_valid J) ∈ N := by
  have hRad : (D.background F p o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  exact flight_probe_trace R (solveEinsteinFlow c).base D.lift_eq hRad hτ hδ hC h

/-- Use the caller's retained inverse at each mark. One exponent and
budget per mark serve both real orientations of its completed image. -/
theorem flight_registered_nuclear (hτ : 0 < τ) (R : StationProbeBox B δ)
    (hδ : δ ≤ min (D.background F p o).small ((D.background F p o).time/τ))
    (hC : B.C ≤ C) (h : ∀ θ hθ, (R.family θ hθ).comparison C)
    {H : Harmonics} (V : ∀ θ ∈ Metric.closedBall u B.r, Inverse H (B.D θ) true C) :
    ∀ θ hθ, ∃ K ≥ (0:ℝ), ∃ j : ℕ, ∀ ζ : ℂ, ‖ζ‖ = 1 →
      ∃ N : Submodule ℝ FaceOneBody, IsClosed (N : Set FaceOneBody) ∧
        StationRealNuclear c N K j ∧
        ∀ G (hG : completed (B.D θ).B G),
          ζ • faceOneBodyOfAmp ((V θ hθ).f G) ((V θ hθ).norm G hG).1 ∈ N := by
  intro θ hθ
  obtain ⟨K,hK,j,N,hN,hTrace,hImage⟩ := flight_registered_trace D F p o hτ R hδ hC h θ hθ
  exact ⟨K,hK,j,flight_nuclear_image (V θ hθ) (R.family θ hθ) hN hTrace hImage⟩

end QG.Scalar.Fields
