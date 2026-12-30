import QG.Scalar.Measurements.Stations.StationFittedNetwork

/-! The two canonical projections of the common physical construction. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The prescribed prior and vacuum reading at all sufficiently small final
radii, with the actual optical inverses and surveyed systems for all large caps. -/
abbrev StationNetworkFamily {c : Constants} {x : Realized c} (w : Field x)
    (e : Canonical.Background x) (S : History → Tangent) {τ : ℝ} (hτ : 0 < τ) : Prop :=
    ∀ (χ : Test) (hχ : Completion χ), ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∃ B : SeedBox e hχ b τ p, B.r = r ∧ StationFittedMarks w S B hτ ∧
      (∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B K) ∧
      (∃ cost, B.EntrancePrices w cost) ∧
      ∃ (I : Band) (hI : I.B ≤ 7*b/8) (C : ℝ)
        (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C),
        let P := B.prior hτ V I hI
        P.center = p ∧ BothFaces w S P ∧
        (∃ D : Diamond e b 0, ∃ V₀ : Inverse modes D false P.C, AtFace w S V₀ ∧
          ∀ L > (0:ℝ), FlatWardData V₀ S L ∧ FlatAccess w V₀ S L) ∧
        (∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ))) ∧
        (∃ (ε cap : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint)
            (A : StationOpticalPair B (2*b) ε cap O Q)
            (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
          max B.C A.large.C ≤ C ∧
          ∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ))) ∧
        (∃ K ≥ (1:ℝ), StationAngularTransport S P K) ∧
        ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C' ≥ C₀,
          ∃ W : Network w S P, W.C = C' ∧ W.C₅ = fiveEncoder ∧
            (∀ j, (W.k j).level = n) ∧ Survey W ∧ Nonempty (StationNetworkPrices W)

/-- Take one of the admitted radii, then the first available cap. -/
theorem StationNetworkFamily.pilot {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {S : History → Tangent} {τ : ℝ} {hτ : 0 < τ}
    (networks : StationNetworkFamily w e S hτ) : Canonical.Pilot w e S := by
  refine ⟨modes,?_⟩
  intro χ hχ
  filter_upwards [networks χ hχ] with a ha
  refine ha.mono fun b hb => hb.mono fun η hr => ?_
  obtain ⟨_,B,_,_,_,_,I,hI,_,V,hCenter,faces,_,_,_,_,C₀,_,_,_,atCap⟩ := hr.exists
  obtain ⟨W,_,_,_,survey,_⟩ := atCap C₀ le_rfl
  exact ⟨B.prior hτ V I hI,hCenter,faces,W,survey⟩

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : EinsteinFlow c} {τ : ℝ}
    (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) (hS : Canonical.Linearizes e S)
    (hτ : 0 < τ) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) (htime : e.time ≤ F.time)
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
      StationWindowPropagation B Q ∧
      ∀ ρ > (0:ℝ), cthickening ρ (closedBall p B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
        ∀ J : SeedPilotAnnulus B, PilotGrazingPaths F J ρ)

include hF hS hτ hLift hRadius hFlow htime hx fitted transport

/-- The same prior supports both readings, the vacuum access data,
the fitted marks and the whole family of calibrated networks.
The crossing is frequent and the final radius remains free. -/
theorem stationNetworks_of_transport :
    StationNetworkFamily w e S hτ := by
  intro χ hχ
  obtain ⟨U,fit⟩ := fitted χ hχ
  obtain ⟨δ,hδ,fields⟩ := transport χ hχ
  obtain ⟨d,hd,_,_,_,select⟩ := fit.networks hLift hRadius hFlow htime sh sectors basis hx hδ
  filter_upwards [select,fields] with a ha testsA
  obtain ⟨ε,O,Q,_,hb⟩ := ha
  refine (hb.and_eventually testsA).mono ?_
  rintro b ⟨hη,testsB⟩
  filter_upwards [hη,testsB] with η hr testsη
  filter_upwards [hr,testsη] with r data tests
  obtain ⟨B,hB,A,T,I,patch,_,marks,lines,cost,prices,R,R₁,hR,hR₁,compare⟩ := data
  obtain ⟨M,hM,N,hN,small,outer,flight⟩ := tests B hB A (le_trans
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))) hd.2) patch R R₁ hR hR₁
  obtain ⟨C,hC,_,V,V₁,probes,hCenter,faces,ρ,hρ,hThick,J,install⟩ :=
    compare M hM N hN small outer
  obtain ⟨waves,packets⟩ := flight V V₁
    (fun θ hθ => (probes.1 θ hθ).2.2.1) (fun θ hθ => (probes.2.1 θ hθ).1)
  obtain ⟨D,V₀,atFace⟩ := faces.1
  refine ⟨B,hB,marks,lines,⟨cost,prices⟩,I,patch.top,C,V,hCenter,faces,⟨D,V₀,atFace,?_⟩,
    fun θ hθ => (probes.1 θ hθ).2.2.1,
    ⟨ε,_,O,Q,A,V₁,hC,fun θ hθ => (probes.2.1 θ hθ).1⟩,
    probes.2.2.1,install waves (packets ρ hρ hThick J)⟩
  intro L hL
  exact ⟨flatWardData_stationaryEquator V₀ hS hL F.base hLift,
    flatAccess_stationaryEquator w V₀ hS hL F.base hLift⟩

/-- Project the common installation at its initial cap. -/
theorem stationPilot_of_transport : Canonical.Pilot w e S := by
  exact (stationNetworks_of_transport w hF hS hτ hLift hRadius hFlow htime
    sh sectors basis hx fitted transport).pilot

/-- The boundary installation at the same witnesses. -/
theorem stationBoundary_of_transport : Canonical.Boundary w e S :=
  (stationPilot_of_transport w hF hS hτ hLift hRadius hFlow htime sh sectors basis hx
    fitted transport).boundary

end QG.Scalar.Measurements.Stations
