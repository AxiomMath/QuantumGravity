import QG.Scalar.Measurements.Stations.StationCorrectedMenus
import QG.Scalar.Measurements.Stations.StationLaunchCalibration
import QG.Scalar.Measurements.Stations.StationLaunchRealization
import QG.Scalar.Measurements.Stations.StationTransportFaces

/-! Both faces and one surveyed physical network on the same prescribed family. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)
open ScalarModel.Stations (faceSlopes)
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ : ℝ}

/-- Install the network using launch menus on the selected physical prior. -/
theorem StationFittedChoices.networksFromMenus {w : Field x} {U : Optical.Annulus e hχ τ}
    {F : EinsteinFlow c} {hF : QG.Scalar.Integration.PilotBounds F e S} {hS : Canonical.Linearizes e S}
    {hτ : 0 < τ} (fit : StationFittedChoices w U hF hS hτ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) (htime : e.time ≤ F.time)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0:ℝ) δ,
    let cap := min (min (min d (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∃ f₀ : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O Q ∧
      ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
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
            P.center = p ∧ BothFaces w S P ∧
            ∃ ρ > (0:ℝ), cthickening ρ (closedBall p B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
            ∃ J : SeedPilotAnnulus B,
            let f := fun (θ : P.box) cell s => T.placed f₀ s (stationCellCoord b θ.val cell)
            StationLaunchMenus w S P f 1 1 → PilotGrazingPaths F J ρ →
            ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C' ≥ C₀,
              ∃ W : Network w S P, W.C = C' ∧ W.C₅ = fiveEncoder ∧
                (∀ j, (W.k j).level = n) ∧ Survey W ∧ Nonempty (StationNetworkPrices W) := by
  obtain ⟨d₁,hd₁,launch⟩ :=
    stationLaunchRealization w hF hS hτ hFlow hLift hRadius htime sh sectors basis hx
  obtain ⟨d₂,hd₂,pilot⟩ := stationLaunchPilots w hF hLift hRadius hτ sh sectors basis hx
  obtain ⟨d,hd,f₀,y,hy,choose⟩ := fit.transport hLift hRadius (lt_min hδ (lt_min hd₁ hd₂))
  refine ⟨d,⟨hd.1,hd.2.trans (min_le_left ..)⟩,?_⟩
  intro cap
  have hSmall : cap ≤ min e.small (e.time/τ) :=
    (min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))
  have hSph : cap ≤ stationSphericalCap e hτ := min_le_right ..
  have hCap : cap ≤ min d₁ d₂ :=
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))).trans
      (hd.2.trans (min_le_right ..))
  refine ⟨f₀,y,hy,?_⟩
  filter_upwards [choose] with a ha
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,hb.mono ?_⟩
  intro b hη
  filter_upwards [hη] with η hη'
  obtain ⟨s,hs,hr⟩ := hη'
  filter_upwards [hr] with r hBox
  obtain ⟨B,hB,A,T,I,patch,hOpt,marks,lines,cost,prices,R,R₁,hR,hR₁,compare⟩ := hBox
  refine ⟨B,hB,A,T,I,patch,hOpt,marks,lines,cost,prices,R,R₁,hR,hR₁,?_⟩
  intro M hM N hN small outer
  obtain ⟨C,hC,vacuum,V,V₁,probes,hCenter,faces,hSlope,hNear⟩ :=
    compare M hM N hN small outer
  obtain ⟨ρ,hρ,hThick,atAnnulus⟩ := pilot B
    (fun θ hθ => (A.small.size θ hθ).trans_le (hCap.trans (min_le_right ..))) V patch.top
  obtain ⟨J⟩ := B.pilot_annulus hτ V patch.top F.base hLift hRadius
  refine ⟨C,hC,vacuum,V,V₁,probes,hCenter,faces,ρ,hρ,hThick,J,?_⟩
  intro f menus paths
  obtain ⟨K,hK,transport⟩ := probes.2.2.1
  exact launch B A.time A.small (hCap.trans (min_le_left ..)) hSph hSmall marks lines prices V
    (fun θ hθ => (probes.1 θ hθ).2.2.1) I patch.top J faces
    (fun θ => ⟨(A.small.family θ.val θ.property).toStationEquatorFamily⟩)
    transport hK zero_lt_one menus
    (fun _ hl => atAnnulus J paths transport hK hs hSlope hNear hl.1 hl.2)

/-- Select the optical pair and the two physical energy tests first.
The corrected waves and forced packets use these inverses and this
same prior. The cap is free above one common threshold at fixed level. -/
theorem StationFittedChoices.networks {w : Field x} {U : Optical.Annulus e hχ τ}
    {F : EinsteinFlow c} {hF : QG.Scalar.Integration.PilotBounds F e S} {hS : Canonical.Linearizes e S}
    {hτ : 0 < τ} (fit : StationFittedChoices w U hF hS hτ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) (htime : e.time ≤ F.time)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d ∈ Ioc (0:ℝ) δ,
    let cap := min (min (min d (min e.small (e.time/τ))) (stationVaryCap hF hS hτ))
      (stationSphericalCap e hτ)
    ∃ f₀ : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O Q ∧
      ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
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
            P.center = p ∧ BothFaces w S P ∧
            ∃ ρ > (0:ℝ), cthickening ρ (closedBall p B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
            ∃ J : SeedPilotAnnulus B,
            StationWindowPropagation B Q → PilotGrazingPaths F J ρ →
            ∃ C₀ ≥ (1:ℝ), ∃ n : ℕ, 14 ≤ n ∧ ∀ C' ≥ C₀,
              ∃ W : Network w S P, W.C = C' ∧ W.C₅ = fiveEncoder ∧
                (∀ j, (W.k j).level = n) ∧ Survey W ∧ Nonempty (StationNetworkPrices W) := by
  obtain ⟨d,hd,selected⟩ :=
    fit.networksFromMenus hLift hRadius hFlow htime sh sectors basis hx hδ
  refine ⟨d,hd,?_⟩
  intro cap
  have hSph : cap ≤ stationSphericalCap e hτ := min_le_right ..
  obtain ⟨f₀,y,hy,choose⟩ := selected
  refine ⟨f₀,y,hy,?_⟩
  filter_upwards [choose] with a ha
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,hb.mono ?_⟩
  intro b hη
  filter_upwards [hη] with η hr
  filter_upwards [hr] with r hBox
  obtain ⟨B,hB,A,T,I,patch,hOpt,marks,lines,cost,prices,R,R₁,hR,hR₁,compare⟩ := hBox
  refine ⟨B,hB,A,T,I,patch,hOpt,marks,lines,cost,prices,R,R₁,hR,hR₁,?_⟩
  intro M hM N hN small outer
  obtain ⟨C,hC,vacuum,V,V₁,probes,hCenter,faces,ρ,hρ,hThick,J,install⟩ :=
    compare M hM N hN small outer
  refine ⟨C,hC,vacuum,V,V₁,probes,hCenter,faces,ρ,hρ,hThick,J,?_⟩
  intro waves
  exact install (probes.correctedMenus hSph hOpt F.base hLift hRadius waves zero_lt_one zero_lt_one)

end QG.Scalar.Measurements.Stations
