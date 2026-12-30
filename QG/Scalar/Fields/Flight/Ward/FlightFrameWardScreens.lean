import QG.Scalar.Fields.Flight.Ward.FlightFrameWardProbes
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardOrdered
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardWindow
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardTests

/-! For any requested power, choose the correction order before
the mark and both signs. Every test is evaluated on the same
closed ball and physical labels as the given rank cone. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations QG.Scalar.Laboratory
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {τ b : ℝ} {χ : Test} {hχ : Completion χ} {center : Param}

local notation "Mat" => Matrix Component Component ℂ

/-- The common ball, angular readout chart and end time are fixed
before the required power. The quantized list precedes the mark,
the tolerance and the two physical labels. -/
def FlightFrameWardScreens (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (T : ℝ) : Prop :=
  ∀ j : ℕ, ∃ (n : ℕ) (I : Set (Time)) (p : Time → Function3)
      (g : Fin n → Param → ℝ → Factor) (P : Fin n → Time → Space3 → Space3 → Mat) (M : ℝ),
    IsOpen I ∧ (∀ θ ∈ closedBall center B.r, (θ,(0:ℝ)) ∈ I) ∧
    FlightFrameCoefficient I p ∧
    (∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) ∧
    (∀ θ ∈ closedBall center B.r, ∃ S : Tangent,
      FlightFrameAt b M (pilotGrazingLogOp (p (θ,0)))
        ((pilotGrazingCorrections g θ).map fun f => f 0) S) ∧
    FlightFrameWardProbes B Q (fun θ => flightFrameTimeUndo p (pilotGrazingCorrections g) θ 0) T j

private theorem ward_probes_transfer {B Y : SeedBox e hχ b τ center}
    (radius : Y.r = B.r) (same : ∀ θ ∈ closedBall center B.r, Y.z θ = B.z θ)
    {Q : Param × QuotientPoint → QuotientPoint} {W : Param → FrameOp} {T : ℝ} {j : ℕ}
    (tests : FlightFrameWardProbes Y Q W T j) : FlightFrameWardProbes B Q W T j := by
  intro D hD
  obtain ⟨δ,hδ,S,hS,ρ,hρ,price⟩ := tests D hD
  refine ⟨δ,hδ,S,hS,ρ,hρ,?_⟩
  intro i a Α f hf
  obtain ⟨M,hM,est⟩ := price i a hf
  refine ⟨M,hM,?_⟩
  intro θ hθ r hr v s hs k hk w u packet y
  have eq : ∀ z, faceWardVariation (Y.D θ) z = faceWardVariation (B.D θ) z := by
    intro z
    unfold faceWardVariation
    rw [same θ hθ]
  have bound := est θ (radius.symm ▸ hθ) r hr v s hs k hk w u packet y
  simpa only [eq] using bound

theorem flight_frame_ward_screens (hχ : Completion χ) (F : EinsteinFlow c)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hSize : e.small ≤ F.size) (hRadius : e.radius ≤ F.base.radius)
    (ht : e.time ≤ F.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (hτ : 0 < τ) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let y : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox e hχ b τ y, B.r = r →
      ∀ T ∈ Ioc 0 b, FlightFrameWardScreens B D.F T := by
  obtain ⟨δ,hδ,probe⟩ := flight_frame_ward_probes F hτ hFlow hLift hRadius hU hV hVU
  obtain ⟨cap,hCap,choose⟩ :=
    flight_frame_ward_ordered hχ F hFlow hLift hSize hRadius ht hGreen hτ hU hV hVU hδ
  filter_upwards [choose] with a ha
  intro D
  filter_upwards [ha D] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro y B hB T hT j
  obtain ⟨Y,eq,same,⟨A⟩,all⟩ := hr B hB
  obtain ⟨m,price⟩ := probe A hCap.2 hT j
  obtain ⟨I,p,n,g,G,screen,echo,_⟩ := all m
  have test := ward_probes_transfer eq same (price screen echo)
  obtain ⟨hI,hsub,_,_,hp,⟨P,hg⟩,_,⟨_,_,K,_,initial⟩,_⟩ := screen
  obtain ⟨R,_,_,_,_,physical⟩ := flight_frame_physical Y hτ F.base hLift hRadius n K 1
  refine ⟨n,I,p,g,P,R,hI,?_,hp,hg,?_,test⟩
  · intro θ hθ
    exact hsub ⟨eq.symm ▸ hθ,neg_lt_zero.mpr hτ,hτ⟩
  intro θ hθ
  have site : θ ∈ closedBall y Y.r := eq.symm ▸ hθ
  obtain ⟨L,hL,realize⟩ := physical θ site
  obtain ⟨slice,len,factors⟩ := initial θ site
  rw [← stationWaveSlice_unique hL slice]
  exact realize _ len factors

end QG.Scalar.Fields
