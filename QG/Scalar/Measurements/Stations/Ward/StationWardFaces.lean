import QG.Scalar.Measurements.Stations.Ward.StationWardRestriction
import QG.Scalar.Measurements.Stations.StationTransportFaces

/-! Both physical entrances before the temporal and grazing estimates. -/

noncomputable section

open Filter Set Metric
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical.Null Canonical.Stations
open Boson Fields QG.Scalar.Geometry QG.Scalar.Laboratory
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {S : History → Tangent} {χ : Test} {hχ : Completion χ} {τ : ℝ}

/-- An outer estimate suffices on every band and at every member of
the radius interval. The low chart is selected before b, η and r. -/
theorem StationWardEstimates.energy (tests : StationWardEstimates e τ)
    (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let p : Param := (Real.pi*c.G*η^2,a)
      ∀ d ∈ Icc b (2*b), ∀ Z : SeedBox e hχ d τ p, Z.r = r →
      ∀ T : ∀ θ ∈ closedBall p Z.r, Amp → FaceAffineL2 (Z.D θ).B,
        (∀ θ hθ, FlightWardOn (Z.D θ) hχ θ τ (T θ hθ)) →
        ∀ I, ∃ A ≥ (1:ℝ), ∀ θ hθ,
          FlightConeEnergy c I A (Z.D θ).regular.2.2.2.2.2.2.1 (T θ hθ) := by
  filter_upwards [tests.restrict hχ G hFlow hLift hSize hRadius ht hGreen hτ,
    self_mem_nhdsWithin (s := Ioi (0:ℝ))] with a ha pos
  obtain ⟨D⟩ := stationLowDomain e G hFlow hLift hχ a hτ
  filter_upwards [ha D,D.weighted (hχ := hχ) pos] with b hb kb
  filter_upwards [hb,kb] with η hη kη
  filter_upwards [hη,kη] with r hr kr
  intro p d hd Z hZ T hT I
  obtain ⟨R,t,ht,transfer⟩ := kr d hd Z hZ
  exact (transfer T hT).2 I ((hr d hd Z hZ T hT R).weights ht I)

/-- Both signed entrances and the second inverse on the same selected
prior. The harmonic system, optical pair and mark probes are retained
before requesting any time-localized bound or grazing evolution. -/
theorem StationFittedChoices.wardFaces {w : Field x} {U : Optical.Annulus e hχ τ}
    {F : EinsteinFlow c} {hF : QG.Scalar.Integration.PilotBounds F e S} {hS : Canonical.Linearizes e S}
    {hτ : 0 < τ} (fit : StationFittedChoices w U hF hS hτ)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hFlow : e.flow = F.flow) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (tests : StationWardEstimates e τ) {δ : ℝ} (hδ : 0 < δ) :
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
        (∃ cost, B.EntrancePrices w cost) ∧
        ∃ C ≥ max B.C A.large.C,
          (∃ D : Diamond e b 0, HEq D (B.D (0,a)) ∧ ∃ V₀ : Inverse modes D false C,
            ∀ L > 0, FlatWardData V₀ S L ∧ FlatAccess w V₀ S L) ∧
          ∃ (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
            (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C),
            StationPhysicalProbes w S U hτ A T patch V V₁ ∧
            let P := B.prior hτ V I patch.top
            P.center = p ∧ BothFaces w S P := by
  obtain ⟨d,hd,f₀,y,hy,select⟩ := fit.transport hLift hRadius hδ
  refine ⟨d,hd,f₀,y,hy,?_⟩
  filter_upwards [select,tests.energy hχ F hFlow hLift hF.size hRadius hF.time hGreen hτ]
    with a ha ea
  obtain ⟨ε,O,Q,hQ,hb⟩ := ha
  refine ⟨ε,O,Q,hQ,(hb.and_eventually ea).mono ?_⟩
  rintro b ⟨hη,eb⟩
  filter_upwards [hη,eb] with η hη' eη
  obtain ⟨_,_,hr⟩ := hη'
  filter_upwards [hr,eη] with r box er
  obtain ⟨B,hB,A,T,I,patch,opt,marks,lines,cost,price,R,R₁,hR,hR₁,applyPrice⟩ := box
  obtain ⟨M,hM,inner⟩ := er b ⟨le_rfl,A.lengths.1.le⟩ B hB R hR I
  obtain ⟨N,hN,outer⟩ :=
    er (2*b) ⟨A.lengths.1.le,le_rfl⟩ A.large (A.same.trans hB) R₁ hR₁ I
  obtain ⟨C,hC,vac,V,V₁,probes,center,faces,_⟩ := applyPrice M hM N hN inner outer
  exact ⟨B,hB,A,T,I,patch,opt,marks,lines,⟨cost,price⟩,C,hC,vac,V,V₁,probes,center,faces⟩

end QG.Scalar.Measurements.Stations
