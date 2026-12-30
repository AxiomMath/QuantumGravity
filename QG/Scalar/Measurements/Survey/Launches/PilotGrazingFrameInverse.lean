import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameExponential
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRotation
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingRotatePart

/-! The actual geometric normalization preserves the odd launch sector. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center}

/-- The leading slice requires no symmetry assumption. For a finite
adjustment only the first member of each real adjoint pair must be
checked. The conclusion applies to every representative of the inverse. -/
theorem pilotGrazingFrameInverse {θ : Param} {D M : ℝ} {A : FrameOp}
    (hA : FlightFrameSlice B θ D A)
    {p : List (Factor)} (factors : ∀ q ∈ p, FlightFrameFactor b M q)
    (covariant : ∀ q ∈ p, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (q.1 v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (q.1 u).val))
    {T : Tangent}
    (inverse : ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (T.inverse f), amplitudePoint h =
      NormedSpace.exp (-A) (p.foldl (fun u q => NormedSpace.exp (-flightFramePart q) u)
        (amplitudePoint hf))) :
    StationRotationMap T.inverse :=
  pilotGrazingFrameExponential (pilotGrazingFrameRotation hA)
    (fun q hq => pilotGrazingRotatePart (factors q hq) (covariant q hq)) inverse

/-- One price on all prior members for the inverse of the uncorrected frame.
Both frame estimates and the formula for the normalized launch are retained. -/
theorem pilotGrazingLeadingInverse (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ R ≥ (1:ℝ), ∃ D ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∃ (A : FrameOp) (T : Tangent),
      FlightFrameSlice B θ D A ∧ StationWaveFrame b R T ∧ StationWaveFrame b R (tangentInv T) ∧
      StationRotationMap T.inverse ∧
      ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (T.inverse f),
        amplitudePoint h = NormedSpace.exp (-A) (amplitudePoint hf) := by
  obtain ⟨R,_,hR,D,hD,slices⟩ := flight_frame_physical B hτ E hLift hRadius 0 0 1
  refine ⟨R,hR,D,hD,?_⟩
  intro θ hθ
  obtain ⟨A,hA,adjust⟩ := slices θ hθ
  have empty : ∀ q ∈ ([] : List (Factor)), FlightFrameFactor b 0 q := by simp
  obtain ⟨T,forward,backward,action⟩ := adjust [] le_rfl empty
  exact ⟨A,T,hA,forward,backward,
    pilotGrazingFrameInverse hA empty (by simp) (fun hf => (action hf).2),
    fun hf => (action hf).2⟩

end QG.Scalar.Measurements.Stations
