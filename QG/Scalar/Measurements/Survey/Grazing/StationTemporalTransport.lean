import QG.Scalar.Measurements.Survey.Grazing.StationResidualTransport
import QG.Scalar.Measurements.Stations.Waves.StationTemporalMenus

/-! Joint optical and grazing tests for the working station family. -/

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
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : EinsteinFlow c} {τ : ℝ}

open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)

/-- On the chosen prior a single compact set of times is requested before
entering the array limits. The caller can select its own period and cutoff.
The same angular transport acts on the launch and on the pilot. -/
theorem stationNetworks_of_temporal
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
    ∀ {y : ℝ} {I : Band} (patch : StationCellPatch b y B.r I),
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
        ∀ {K : ℝ}, 1 ≤ K → StationAngularTransport S (B.prior hτ V I patch.top) K →
        ∀ J : SeedPilotAnnulus B, PilotGrazingPaths F J ρ) :
    StationNetworkFamily w e S hτ := by
  intro χ hχ
  obtain ⟨U,fit⟩ := fitted χ hχ
  obtain ⟨δ,hδ,fields⟩ := transport χ hχ
  obtain ⟨d,hd,_,_,_,select⟩ :=
    fit.networksFromMenus hLift hRadius hFlow htime sh sectors basis hx hδ
  filter_upwards [select,fields] with a ha testsA
  obtain ⟨ε,O,Q,_,hb⟩ := ha
  refine (hb.and_eventually testsA).mono ?_
  rintro b ⟨hη,testsB⟩
  filter_upwards [hη,testsB,stationGrazing_small e χ a hδ] with η hr testsη thick
  filter_upwards [hr,testsη] with r data tests
  obtain ⟨B,hB,A,T,I,patch,hMatch,marks,lines,cost,prices,R,R₁,hR,hR₁,compare⟩ := data
  obtain ⟨M,hM,N,hN,small,outer,flight⟩ := tests B hB A (le_trans
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))) hd.2) patch R R₁ hR hR₁
  obtain ⟨C,hC,_,V,V₁,probes,hCenter,faces,ρ,hρ,hThick,J,install⟩ :=
    compare M hM N hN small outer
  obtain ⟨waves,packets⟩ := flight V V₁
    (fun θ hθ => (probes.1 θ hθ).2.2.1) (fun θ hθ => (probes.2.1 θ hθ).1)
  obtain ⟨D,V₀,atFace⟩ := faces.1
  obtain ⟨times,hTimes,hRange,_,atWindow⟩ :=
    probes.temporalMenus hF hS hLift hRadius ((min_le_left ..).trans (min_le_right ..))
      (min_le_right ..) hMatch
  obtain ⟨l,hl,ψ,hψ,hPrice⟩ := waves times hTimes hRange
  obtain ⟨_,_,_,_,_,_,menus⟩ := atWindow l hl ψ hψ
  obtain ⟨K,hK,hAngular⟩ := probes.2.2.1
  have paths := packets ρ hρ hThick
    (thick B.positive.1.le hρ.le (fun _ h => (hThick h).2)) hK hAngular J
  refine ⟨B,hB,marks,lines,⟨cost,prices⟩,I,patch.top,C,V,hCenter,faces,⟨D,V₀,atFace,?_⟩,
    fun θ hθ => (probes.1 θ hθ).2.2.1,
    ⟨ε,_,O,Q,A,V₁,hC,fun θ hθ => (probes.2.1 θ hθ).1⟩,probes.2.2.1,
    install (menus hPrice zero_lt_one zero_lt_one) paths⟩
  intro L hL
  exact ⟨flatWardData_stationaryEquator V₀ hS hL F.base hLift,
    flatAccess_stationaryEquator w V₀ hS hL F.base hLift⟩

end QG.Scalar.Measurements.Stations
