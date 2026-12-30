import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScreen
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEcho

/-! Uniform low-incident Ward echoes on the optical rectangle. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 5100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

def FlightFrameWardEchoes (F : EinsteinFlow c) (V : In) (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (W : Param → ℝ → FrameOp) (m : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ θ ∈ closedBall center B.r, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b), ∀ d : Space3, ‖d‖ = 1 →
      let y := Q (θ,s,r)
      FlightFrameWardEcho F (energyData c (B.z θ)) V (W θ) y.1 (y.2 • d) N A l C m

theorem flight_frame_ward_echoes (F : EinsteinFlow c) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) (hχ : Completion χ) :
    ∃ cap₀ > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let y : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox e hχ b τ y, B.r = r →
      ∀ {cap ε : ℝ} {O Q}, StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
      ∀ {m : ℕ} {I : Set (Time)} {p : Time → Function3} {n : ℕ}
        {g : Fin n → Param → ℝ → Factor} {G},
        FlightFrameTimeScreen F V B Q m I p g G →
        FlightFrameWardEchoes F V B Q (flightFrameTimeUndo p (pilotGrazingCorrections g)) m := by
  obtain ⟨cap₀,hcap₀,_,_,core⟩ := flight_frame_time_core F hτ
  obtain ⟨T,hT,R,hR,dates⟩ := flight_frame_time_interval F hτ hFlow hLift hχ
  refine ⟨cap₀,hcap₀,?_⟩
  filter_upwards [dates] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro y B hB cap ε O Q A hcap m I p n g G screen
  obtain ⟨hI,hSub,hF,hG,_,_,_,_,⟨M,D,hD,flow⟩,_,_⟩ := screen
  have hσ : 0 < τ/2 := by positivity
  have hστ : τ/2 < τ := by linarith only [hτ]
  have hTσ : T ≤ τ/2 := by linarith only [hτ,hT.2]
  have date := hr B hB A
  have start (θ) (hθ : θ ∈ closedBall y B.r) (v) (hv : SmoothEnergy v) :
      F.tangent (energyData c (B.z θ)) v 0 =ᵐ[volume] v := by
    obtain ⟨⟨_,_,solved⟩,_⟩ :=
      core (CarrierLabels.smoothLabels c (B.z θ))
        ((A.small.size θ hθ).le.trans hcap) (t := 0) (by simpa using hτ.le)
    exact solved.initial v hv
  intro N L hL
  let K := closedBall y B.r ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have hKI : K ⊆ I :=
    fun w hw => hSub ⟨hw.1,abs_lt.mp ((abs_le.mpr hw.2).trans_lt hστ)⟩
  obtain ⟨C,hC,echo⟩ := flight_frame_ward_echo hI hK hKI hF hG hV hT.1 hTσ hR hD m M N hL
  refine ⟨C,hC,?_⟩
  filter_upwards [echo] with l test
  intro θ hθ s hs u hu d hd
  obtain ⟨ht,hy⟩ := (date θ hθ).2 s hs u hu
  obtain ⟨hFrame,hFlow⟩ := flow θ hθ
  obtain ⟨hW,_,symm,_⟩ := hFrame 0 (by simpa using hσ.le)
  apply test θ (date θ hθ).1 hFlow hW (start θ hθ) symm _ ht
  · intro t h
    refine ⟨hθ,abs_le.mp ((abs_add_le _ t).trans ?_)⟩
    linarith only [ht,abs_le.mpr h,hT.2]
  · rw [norm_smul,hd,mul_one,Real.norm_eq_abs]
    exact hy

end QG.Scalar.Fields
