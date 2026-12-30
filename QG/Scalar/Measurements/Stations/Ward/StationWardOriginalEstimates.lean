import QG.Scalar.Measurements.Stations.Ward.StationWardOriginalOrder
import QG.Scalar.Measurements.Stations.Ward.StationWardAverageEstimates
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOrdered

/-! Install the two original-field estimates on the ordered optical pair at the prescribed
centre and the registered radius. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open NativePilotAdmission PilotGrazingAmbient

attribute [local instance] frameTangentTopology

local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

/-- The physical estimates concern the original field on B. The
optical box Y uses the same labels. Its actual screen and low incident
echo are available at any requested correction order. -/
def StationWardOriginalEstimates (F : EinsteinFlow c) (e : Canonical.Background x) (τ : ℝ) :
    Prop :=
  ∀ (χ : Test) (hχ : Completion χ) {V : In},
  (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
    radialMeshFibreProjection k (fun a => v a k)) →
  ∃ δ > (0:ℝ), ∀ cap ∈ Ioc (0:ℝ) δ,
  ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
  ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    let p : Param := (Real.pi*c.G*η^2,a)
    ∀ B : SeedBox e hχ b τ p, B.r = ρ → StationProbeBox B cap →
    ∀ Y : SeedBox e hχ b τ p, Y.r = B.r → (∀ θ ∈ closedBall p B.r, Y.z θ = B.z θ) →
      StationOpticalPair Y (2*b) D.ε cap D.O D.F →
    ∀ (R : StationRankBox D B) (H : ∀ θ ∈ closedBall p B.r, Amp → FaceAffineL2 (B.D θ).B),
      (∀ θ hθ, FlightWardOn (B.D θ) hχ θ τ (H θ hθ)) →
      ∃ s t r z T h : ℝ, StationWardStrip s t (b/4) r z b ∧ t ≤ T ∧ T < h ∧ h < b ∧
      ∃ ψ : QuotientPoint → ℝ, StationWaveWindow 0 T h ψ ∧
        (∀ q ∈ Icc s t ×ˢ Icc (0:ℝ) z, ψ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ∃ C : ∀ θ hθ, StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) (H θ hθ),
      (∀ n : ℕ, ∃ m : ℕ, ∃ A ≥ (0:ℝ), ∀ θ hθ, (C θ hθ).WardRadial ψ n m A) ∧
      ∃ l P : ℕ, ∀ J ≥ 17, ∀ d : ℕ, ∃ m : ℕ, ∀ (I : Set (Time)) (p₀ : Time → Function3)
        {n : ℕ} (g : Fin n → Param → ℝ → Factor)
        (G : Component → Component → Fin (n+1) → Time → Symbol),
        FlightFrameTimeScreen F V Y D.F m I p₀ g G →
        let W := flightFrameTimeUndo p₀ (pilotGrazingCorrections g)
        FlightFrameWardEchoes F V Y D.F W m →
        ∀ L ≥ (1:ℝ), ∃ Q > (1:ℝ), ∃ S ≥ (2:ℝ), ∃ A ≥ (0:ℝ), ∀ θ hθ,
          (C θ hθ).WardCleared T ψ (W θ 0) Q S A l P J d L

set_option backward.isDefEq.respectTransparency false in
/-- Choose corrections after the required decay exponent, apply the ordered screen on Y,
and trade both radial powers before the signed average. No comparison of different labels
is needed. -/
theorem StationWardOriginalEstimates.averages {F : EinsteinFlow c}
    (tests : StationWardOriginalEstimates F e τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hSize : e.small ≤ F.size) (hRadius : e.radius ≤ F.base.radius)
    (ht : e.time ≤ F.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (hτ : 0 < τ) : StationWardAverageEstimates e τ := by
  intro χ hχ
  obtain ⟨U,V,hU,hV,hVU⟩ := flight_frame_slots
  obtain ⟨δ,hδ,estimate⟩ := tests χ hχ hV
  obtain ⟨cap,hcap,ordered⟩ := flight_frame_ward_ordered hχ F hFlow hLift hSize hRadius ht
    hGreen hτ hU hV hVU hδ
  refine ⟨cap,hcap.1,?_⟩
  filter_upwards [estimate cap hcap,ordered] with a ha fa
  intro D
  filter_upwards [ha D,fa D] with b hb fb
  filter_upwards [hb,fb] with η hη fη
  filter_upwards [hη,fη] with ρ hρ fρ
  intro p B hB box R H hH
  obtain ⟨Y,size,same,⟨pair⟩,screens⟩ := fρ B hB
  obtain ⟨s,t,r,z,T,h,strip,stop,hT,hh,ψ,cut,one,C,ordinary,l,P,signed⟩ :=
    hρ B hB box Y size same pair R H hH
  obtain ⟨⟨m,K,low⟩,order⟩ := stationWardOriginalOrder R H C
    (strip.geometry.1.trans_le stop) hT hh cut ordinary l P
  refine ⟨s,t,r,z,T,h,strip,stop,hT,hh,ψ,cut,one,C,m,K,low,?_⟩
  intro N
  obtain ⟨J,hJ,d,price⟩ := order N
  obtain ⟨m',test⟩ := signed J hJ d
  obtain ⟨I,p₀,n,g,G,screen,echo,_⟩ := screens m'
  have cleared := test I p₀ g G screen echo
  obtain ⟨hI,sub,_,_,hp,⟨A,hg⟩,_,⟨_,_,K',_,initial⟩,⟨_,D₀,hD,flow⟩,_,_⟩ := screen
  obtain ⟨M',_,_,_,_,physical⟩ := flight_frame_physical Y hτ F.base hLift hRadius n K' 1
  have member (θ) (hθ : θ ∈ closedBall p B.r) : θ ∈ closedBall p Y.r := size.symm ▸ hθ
  have sites (θ) (hθ : θ ∈ closedBall p B.r) : (θ,(0:ℝ)) ∈ I :=
    sub ⟨member θ hθ,neg_lt_zero.mpr hτ,hτ⟩
  refine ⟨n,I,p₀,g,A,M',hI,sites,hp,hg,?_,?_⟩
  · intro θ hθ
    obtain ⟨slice,len,factors⟩ := initial θ (member θ hθ)
    obtain ⟨Z,hZ,frame⟩ := physical θ (member θ hθ)
    rw [← stationWaveSlice_unique hZ slice]
    exact frame _ len factors
  let W := flightFrameTimeUndo p₀ (pilotGrazingCorrections g)
  have sizeW (θ) (hθ : θ ∈ closedBall p B.r) : ‖W θ 0‖ ≤ D₀ :=
    ((flow θ (member θ hθ)).1 0 (by simpa only [abs_zero] using (half_pos hτ).le)).1
  intro L hL
  obtain ⟨Q,hQ,A',hA,bound⟩ := price (fun θ => W θ 0) hD sizeW cleared L hL
  exact ⟨Q,hQ,A',hA,fun θ hθ => ⟨J,bound θ hθ⟩⟩

end QG.Scalar.Measurements.Stations
