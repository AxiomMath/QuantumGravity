import QG.Scalar.Fields.Flight.Instruments.FlightSeed
import QG.Scalar.Fields.Flight.Instruments.FlightUniform
import QG.Scalar.Measurements.Stations.Optics.StationOpticalData

/-! The order-six cap precedes the choice of optical pair. Both signs
of the date and both orientations of the field letter use one fit. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition QG.Scalar.Laboratory QG.Approximation
open QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

/-- One cap and the actual Green bound suffice for any selected box.
The same smooth centre works on all compact column tests and all
members of a prescribed countable family of compact label sets. -/
theorem flight_registered_prior {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : QG.Scalar.Integration.RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    {χ : Test} (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ) :
    let w := D.field F p o
    ∃ d > (0:ℝ), ∀ {b : ℝ} {u : Param}
      (B : SeedBox (D.background F p o) hχ b τ u) {δ : ℝ}, δ ≤ d → StationProbeBox B δ →
      let α := ↥(Metric.closedBall u B.r) × ↥(Icc (-τ) τ)
      let h := fun i : α => [(B.z i.1.val,i.2.val)]
      (∀ (i : α) f, Amplitude f → normAmp ((D.S (h i)).inverse f) ≤ D.greenBound * normAmp f) ∧
      ∀ K : ℕ → Set Amp, (∀ j, IsCompact (ampLp '' K j)) →
        (∀ j f, f ∈ K j → Amplitude f) →
        ∃ y : ℝ → α → Amp, (∀ l i, SmoothEnergy (y l i) ∧ Amplitude (toAmp c (y l i))) ∧
          (∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i, xNorm 6 (y l i -
            Canonical.follow (D.background F p o) (h i)) ≤ ε) ∧
          ∀ j (V : Set completedHilbert.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
            ∀ i : α, ∀ f ∈ K j, ∀ v ∈ V,
              let W := cis (-2*l*(pairAmp (toAmp c (y l i)) f).im) •
                (faceFlight w (B.z i.1.val) l i.2.val).pull (unitaryOp (w.W (dilate l f)))
              let R := unitaryOp ((D.final F p o).F.D ((D.S (h i)).inverse f))
              ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε := by
  intro w
  obtain ⟨d,hd,_,useBox⟩ := flight_seed_good (D.background F p o)
    (Geometry.solveEinsteinFlow c) D.flow D.pilot.time hχ hτ
  refine ⟨d,hd,?_⟩
  intro b u B δ hδ A α h
  have good := useBox B fun θ hθ => (A.size θ hθ).le.trans hδ
  have mem (i : α) : h i ∈ (fun q : Param × ℝ => [(B.z q.1,q.2)]) ''
      (Metric.closedBall u B.r ×ˢ Icc (-τ) τ) :=
    ⟨(i.1.val,i.2.val),⟨i.1.property,i.2.property⟩,rfl⟩
  have green : QG.Scalar.Integration.SignedGreen (Geometry.solveEinsteinFlow c) (D.background F p o) D.greenBound :=
    D.green (D.background F p o) rfl rfl le_rfl le_rfl le_rfl
  constructor
  · intro i f hf
    have self : Mark (h i) (h i) :=
      Or.inr ⟨0,by simp [h],1,⟨zero_le_one,le_rfl⟩,by simp [h,prefixAt]⟩
    have hb := markedInverse_le_pow_of_signedGreen (D.background F p o) D.S D.linearizes
      D.greenPos green (goodFamily_regular (D.background F p o) good (mem i)) self hf
    change normAmp ((D.S (h i)).inverse f) ≤ D.greenBound ^ 1 * normAmp f at hb
    rwa [pow_one] at hb
  intro K hK hValid
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  exact flight_uniform (x := D.final F p o) (w := w) (e := D.background F p o) (T := D.S)
    (factors := D.factors F p o) (F := Geometry.solveEinsteinFlow c) (A := lateShear c)
    (S := completedSectors) (B := whiteBasis) rfl rfl orders assigned (D.centres F p o le_rfl)
    low D.linearizes D.greenPos green good (by rintro _ ⟨_,_,rfl⟩; rfl) (marks _ good)
    (α := α) (fun i => B.z i.1.val) (fun i => i.2.val) mem K hK hValid

end QG.Scalar.Fields
