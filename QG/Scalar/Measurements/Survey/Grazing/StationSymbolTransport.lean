import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPhysicalPaths
import QG.Scalar.Measurements.Survey.Grazing.StationTemporalTransport

/-! Use the local field estimates with the common boundary and pilot system. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : EinsteinFlow c} {τ : ℝ}

open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)

/-- Use the two finite-profile energy comparisons and the time and symbol
tests on the same optical pair. The signs refer to the actual Einstein
generator, with the prescribed widening for the nearby prediction. -/
theorem stationNetworks_of_symbols {smallRow : Bool}
    (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    (fitted : ∀ (χ : Test) (hχ : Completion χ), ∃ U : Optical.Annulus e hχ τ,
      StationFittedChoices w U hF hS hτ)
    (transport : ∀ (χ : Test) (hχ : Completion χ), ∃ δ > (0:ℝ),
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ (B : SeedBox e hχ b τ p), B.r = r →
    ∀ {cap ε : ℝ} {O Q} (A : StationOpticalPair B (2*b) ε cap O Q), cap ≤ δ →
    ∀ {y : ℝ} {I : Band}, StationCellPatch b y B.r I →
    ∀ (R : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
      (R₁ : ∀ θ ∈ closedBall p A.large.r, Amp → FaceAffineL2 (A.large.D θ).B),
    (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (R θ hθ)) →
    (∀ θ hθ, FlightWardOn (A.large.D θ) hχ θ τ (R₁ θ hθ)) →
    ∃ M ≥ (1:ℝ), ∃ N ≥ (1:ℝ),
      (∀ θ hθ, FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 (R θ hθ)) ∧
      (∀ θ hθ, FlightConeEnergy c I N (A.large.D θ).regular.2.2.2.2.2.2.1 (R₁ θ hθ)) ∧
      ∀ {C : ℝ} (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
        (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
      (∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ))) →
      (∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ))) →
      (∀ J : Set ℝ, IsCompact J → J ⊆ Ioo 0 b →
        ∃ l ∈ Ioo 0 b, ∃ ψ, StationTimeCutoff J l ψ ∧ StationTemporalEstimate B Q l ψ) ∧
      ∀ ρ > (0:ℝ), cthickening ρ (closedBall p B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
        (∀ β ∈ cthickening ρ (closedBall p B.r),
          xNorm 6 (energyData c (seedLabel c χ β)) < δ) →
        ∀ J : SeedPilotAnnulus B, PilotGrazingFrameSymbols F J ρ smallRow) :
    StationNetworkFamily w e S hτ := by
  obtain ⟨d,hd,paths⟩ := pilotGrazingPaths_of_symbols F hτ smallRow
  apply stationNetworks_of_temporal w hF hS hτ hLift hRadius hFlow hF.time sh sectors basis hx fitted
  intro χ hχ
  obtain ⟨δ,hδ,fields⟩ := transport χ hχ
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  filter_upwards [fields] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r tests
  intro p B hr cap ε O Q A hCap y I patch R R₁ hR hR₁
  obtain ⟨M,hM,N,hN,first,second,read⟩ :=
    tests B hr A (hCap.trans (min_le_left ..)) patch R R₁ hR hR₁
  refine ⟨M,hM,N,hN,first,second,?_⟩
  intro C V V₁ hV hV₁
  obtain ⟨window,symbols⟩ := read V V₁ hV hV₁
  refine ⟨window,?_⟩
  intro ρ hρ thick small K _ angular J
  have onBox θ (hθ : θ ∈ closedBall p B.r) : xNorm 6 (energyData c (B.z θ)) < d := by
    rw [B.label θ (B.covers hθ)]
    exact (small θ (self_subset_cthickening _ hθ)).trans_le (min_le_right ..)
  exact paths hF hFlow hRadius hLift B onBox thick V patch.top angular J
    (symbols ρ hρ thick (fun β hβ => (small β hβ).trans_le (min_le_left ..)) J)

end QG.Scalar.Measurements.Stations
