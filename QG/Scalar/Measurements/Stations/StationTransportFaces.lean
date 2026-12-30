import QG.Scalar.Fields.Flight.Optics.FlightConeTransport
import QG.Scalar.Measurements.Survey.Rim.PilotRimReference
import QG.Scalar.Measurements.Stations.StationFittedFaces

/-! The finite energy transport tests and stationary slope margin at one selection. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)
open ScalarModel.Stations (faceSlopes)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ : ℝ}

/-- The reference lower bound precedes the last radius choice and both
density tests. The same positive inverses carry both faces, the physical
menus, and the compact launches. -/
theorem StationFittedChoices.transport {w : Field x} {U : Optical.Annulus e hχ τ}
    {F : EinsteinFlow c} {hF : QG.Scalar.Integration.PilotBounds F e S} {hS : Canonical.Linearizes e S}
    {hτ : 0 < τ} (fit : StationFittedChoices w U hF hS hτ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0:ℝ) δ,
    let cap := min (min (min d (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∃ f₀ : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O Q ∧
      ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ s > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∃ B : SeedBox e hχ b τ p, B.r = r ∧
      ∃ (A : StationOpticalPair B (2*b) ε cap O Q)
        (T : StationCellChoice (stationCellMatrix 9 U.Z.wave f₀)
          (stationCellDomain U.Y U.A U.R U.E U.H) c.G b p y B.r)
        (I : Band) (patch : StationCellPatch b y B.r I),
        U.Z.optical B I Q ∧ StationFittedMarks w S B hτ ∧
        (∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) → FlightLines w S B K) ∧
        ∃ cost, B.EntrancePrices w cost ∧
        ∃ (R : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B)
          (R₁ : ∀ θ ∈ closedBall p A.large.r, Amp → FaceAffineL2 (A.large.D θ).B),
          (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (R θ hθ)) ∧
          (∀ θ hθ, FlightWardOn (A.large.D θ) hχ θ τ (R₁ θ hθ)) ∧
          ∀ M ≥ (1:ℝ), ∀ N ≥ (1:ℝ),
          (∀ θ hθ, FlightConeEnergy c I M (B.D θ).regular.2.2.2.2.2.2.1 (R θ hθ)) →
          (∀ θ hθ, FlightConeEnergy c I N (A.large.D θ).regular.2.2.2.2.2.2.1 (R₁ θ hθ)) →
          ∃ C ≥ max B.C A.large.C,
          (∃ D : Diamond e b 0, HEq D (B.D (0,a)) ∧ ∃ V₀ : Inverse modes D false C,
            ∀ L > 0, FlatWardData V₀ S L ∧ FlatAccess w V₀ S L) ∧
          ∃ (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
            (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
            StationPhysicalProbes w S U hτ A T patch V V₁ ∧
            let P := B.prior hτ V I patch.top
            let f := fun θ => faceSlopes (P.D θ).g b
            P.center = p ∧ BothFaces w S P ∧
            (∀ v : Param, s * ‖v‖ ≤ ‖fderiv ℝ f P.center v‖) ∧
            ∀ θ ∈ P.box, ‖fderiv ℝ f θ - fderiv ℝ f P.center‖ ≤ s/4 := by
  obtain ⟨d,hd,⟨f₀,y,hy,hSelect⟩,hFit⟩ := fit δ hδ
  refine ⟨d,hd,f₀,y,hy,?_⟩
  filter_upwards [hSelect] with a ha
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,hb.mono ?_⟩
  intro b hη
  filter_upwards [hη] with η hr
  obtain ⟨_,B₀,_⟩ := hr.exists
  obtain ⟨s,hs,hRank⟩ := B₀.rimReference F.base hLift hRadius
  refine ⟨s,hs,?_⟩
  filter_upwards [hr,hRank] with r hBox hSlope
  obtain ⟨B,hB,A,T,I,patch,hOpt,cost,hPrice,hInstall⟩ := hBox
  obtain ⟨hMarks,hLines⟩ := hFit B A
  obtain ⟨R,R₁,hR,hR₁,hTransport⟩ := flight_cone_transport A
  refine ⟨B,hB,A,T,I,patch,hOpt,hMarks,hLines,cost,hPrice,R,R₁,hR,hR₁,?_⟩
  intro M hM N hN hSmall hOuter
  obtain ⟨C,hC,h₀,h₁⟩ := hTransport I M N hM hN hSmall hOuter
  obtain ⟨hVac,V,V₁,hProbe,hCenter,hFaces⟩ := hInstall C hC h₀ h₁
  subst r
  exact ⟨C,hC,hVac,V,V₁,hProbe,hCenter,hFaces,hSlope B rfl⟩

end QG.Scalar.Measurements.Stations
