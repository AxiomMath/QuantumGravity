import QG.Scalar.Fields.Flight.Instruments.FlightNuclearPhase
import QG.Scalar.Fields.Flight.Instruments.FlightStation
import QG.Scalar.Measurements.Stations.Optics.StationEntranceFamily
import QG.Scalar.Measurements.Stations.Rays.StationIncidentFiniteCP
import QG.Scalar.Measurements.Stations.Writing.StationWriterChange

/-! Both compression comparisons on the registered cut. The remaining
positive trace input is on the signed compact-source image alone. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Canonical.Stations Boson Witness QG.Scalar.Laboratory QG.Approximation
open QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Stations
open _root_.QG.Scalar.Geometry (solveEinsteinFlow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics}

/-- One closed real trace space on the signed compact-source solutions
supplies the two phases required by the change of writer and unused-mode
test for any positive inverse of the same diamond. -/
theorem flight_tight (w : Field x) (V : Inverse H D true C)
    (W : StationEnergyFamily D true) (S : Sectors x.H) (B : WhiteBasis) (A : Shear c)
    (hx : x.θ.boundary = A.boundary S B)
    {K : ℝ} {m : ℕ} {N : Submodule ℝ FaceOneBody}
    (hK : 0 ≤ K) (hN : IsClosed (N : Set FaceOneBody)) (h : StationRealNuclear c N K m)
    (hImage : ∀ J : StationCompactSource D,
      faceOneBodyOfAmp (W.incident J) (W.incident_valid J) ∈ N) :
    StationWriterChange w V A B ∧ ∀ R > 0, FaceInputTightness w V R := by
  obtain ⟨_,_,h₁,hV⟩ := flight_nuclear_image V W hN h hImage 1 norm_one
  have hChange := stationWriterChange w V S B B A hx hK h₁
    (fun G hG => by simpa only [one_smul] using hV G hG)
  obtain ⟨N',hClosed,hI,hV'⟩ := flight_nuclear_image V W hN h hImage Complex.I Complex.norm_I
  exact ⟨hChange,stationInputTightness w V D.regular.2.2.2.2.1 hK N' hClosed hI hV' A B hChange⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two flights and both positive tightness phases at the exact
registered entrance. One signed compact trace bound remains for each
positive mark, with its own constants. -/
theorem flight_both_faces {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    {χ : Test} {hχ : Completion χ} {τ cost : ℝ} {u : Param}
    (B : SeedBox (D.background F p o) hχ b τ u) (hτ : 0 < τ)
    (hPrice : B.EntrancePrices (D.field F p o) cost)
    {d : Diamond (D.background F p o) b 0} (hd : HEq d (B.D (0,u.2)))
    (V₀ : Inverse Barriers.modes d false C)
    (V : ∀ θ ∈ Metric.closedBall u B.r, Inverse Barriers.modes (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (W : ∀ θ ∈ Metric.closedBall u B.r, StationEnergyFamily (B.D θ) true)
    (hTrace : ∀ θ hθ, ∃ K ≥ (0 : ℝ), ∃ (j : ℕ) (N : Submodule ℝ FaceOneBody),
      IsClosed (N : Set FaceOneBody) ∧ StationRealNuclear c N K j ∧
      ∀ J : StationCompactSource (B.D θ),
        faceOneBodyOfAmp ((W θ hθ).incident J) ((W θ hθ).incident_valid J) ∈ N) :
    BothFaces (D.field F p o) D.S (B.prior hτ V I hI) := by
  let w := D.field F p o
  have hRad : (D.background F p o).radius ≤ (solveEinsteinFlow c).base.radius := by
    rw [← D.base]
    exact D.radius.le.trans (D.A.subset.trans D.A.gradient.subset)
  have hT₀ := (B.vacuum_tight (solveEinsteinFlow c) D.flow D.lift_eq hRad D.pilot.time
    (D.green _ rfl rfl le_rfl le_rfl le_rfl) hτ hd w V₀ completedSectors whiteBasis
    whiteBasis (lateShear c) rfl).2
  refine hPrice.bothFaces D.S hτ V₀ V I hI hT₀ ?_ ?_ ?_
  · intro A hA K hK hs
    exact stationFaceCompression_of_flight w V₀ D.S A hA (lateShear c) completedSectors whiteBasis
      rfl K (flight_registered D F p o orders low marks d hK hs)
  · intro θ hθ
    obtain ⟨_,hK,_,_,hN,h,hImage⟩ := hTrace θ hθ
    exact (flight_tight w (V θ hθ) (W θ hθ) completedSectors whiteBasis
      (lateShear c) rfl hK hN h hImage).2
  · intro θ hθ A hA K hK hs
    exact stationFaceCompression_of_flight w (V θ hθ) D.S A hA (lateShear c) completedSectors
      whiteBasis rfl K (flight_registered D F p o orders low marks (B.D θ) hK hs)

end QG.Scalar.Fields
