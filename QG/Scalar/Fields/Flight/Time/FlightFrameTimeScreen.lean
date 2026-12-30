import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEvolution
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeInterval
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEcho
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLow
import QG.Scalar.Measurements.Stations.Waves.StationWaveInitialFrame

/-! On one optical pair the same ordered frame supplies the uncut
time-zero inverse, the adjoint equation and both packet estimates.
The size cap precedes all choices of carrier, sign and order. -/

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

/-- Estimates on the actual moving correction list. The short optical
dates work for every direction, including the spatial centre. -/
def FlightFrameTimeScreen (F : EinsteinFlow c) (V : In)
    (B : SeedBox e hχ b τ center) (Q : Param × QuotientPoint → QuotientPoint)
    (m : ℕ) (I : Set (Time)) (p : Time → Function3)
    {n : ℕ} (g : Fin n → Param → ℝ → Factor)
    (G : Component → Component → Fin (n+1) → Time → Symbol) : Prop :=
  let S := closedBall center B.r
  let a := pilotGrazingCorrections g
  let W := flightFrameTimeUndo p a
  IsOpen I ∧ S ×ˢ Ioo (-τ) τ ⊆ I ∧
    FlightFrameDegree I 1 (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) ∧
    (∀ i j r, FlightFrameSeparable I (G i j r) 0) ∧ FlightFrameCoefficient I p ∧
    (∃ P : Fin n → Time → Space3 → Space3 → Mat,
      ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i)) ∧
    (∃ δ > (0:ℝ), ∀ θ ∈ S, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b),
      let f := fun q => Q (θ,q)
      let t := fderiv ℝ f (s,r) (1,0)
      let y := f (s,r)
      |y.1| < τ/4 ∧ |y.2| ≤ 1 ∧ δ ≤ t.1 ∧
        ∀ a : Space3, ‖a‖ = 1 → ∀ k : Space3, 1/2 ≤ ‖k‖ → ‖k‖ ≤ 2 →
          δ ≤ t.1 * (flightFrameFrequency F χ (θ,y.1) (y.2 • a) k).re - t.2 * ⟪a,k⟫_ℝ) ∧
    (∃ d ≥ (0:ℝ), ∃ K ≥ (1:ℝ), ∀ θ ∈ S,
      FlightFrameSlice B θ d (pilotGrazingLogOp (p (θ,0))) ∧
        let q := (a θ).map fun f => f 0
        q.length ≤ n ∧ ∀ h ∈ q, FlightFrameFactor b K h) ∧
    (∃ M : ℕ, ∃ D ≥ (1:ℝ), ∀ θ ∈ S,
      (∀ t, |t| ≤ τ/2 → ‖W θ t‖ ≤ D ∧
        (∀ u, W θ t u = stationWaveUndo (pilotGrazingLogOp (p (θ,t)))
          ((a θ).map fun f => f t) u) ∧
        (∀ u v, (⟪W θ t u,W θ t v⟫_ℂ).im = (⟪u,v⟫_ℂ).im) ∧
          Function.Surjective (W θ t)) ∧
      FlightFrameTimeFlow F χ (energyData c (B.z θ)) V (W θ) G θ (τ/2) D m M) ∧
    (∀ j, ∃ C ≥ (0:ℝ), ∀ θ ∈ S,
      FlightFrameTimeLow F (energyData c (B.z θ)) τ (W θ 0) j C) ∧
    ∀ N : ℕ, ∀ A ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∀ᶠ l : ℝ in atTop,
      ∀ θ ∈ S, ∀ s ∈ Icc 0 b, ∀ r ∈ Icc 0 (2*b), ∀ d : Space3, ‖d‖ = 1 →
        let y := Q (θ,s,r)
        FlightFrameTimeEcho F (energyData c (B.z θ)) V (W θ) y.1 (y.2 • d) N A l C m

theorem flight_frame_time_screen (F : EinsteinFlow c) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) (hχ : Completion χ) :
    ∃ cap₀ > (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ),
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let y : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox e hχ b τ y, B.r = r →
      ∀ {cap ε : ℝ} {O Q}, StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
      ∀ m : ℕ, ∃ (I : Set (Time)) (p : Time → Function3) (n : ℕ)
        (g : Fin n → Param → ℝ → Factor)
        (G : Component → Component → Fin (n+1) → Time → Symbol),
        FlightFrameTimeScreen F V B Q m I p g G := by
  obtain ⟨d,hd,solve⟩ := flight_frame_time_evolution F hτ hU hV hVU
  obtain ⟨q,hq,low⟩ := flight_frame_time_low F hτ hU hVU
  obtain ⟨T,hT,R,hR,dates⟩ := flight_frame_time_interval F hτ hFlow hLift hχ
  refine ⟨min d q,lt_min hd hq,?_⟩
  filter_upwards [dates] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with η hη
  filter_upwards [hη] with r hr
  intro y B hB cap ε O Q A hcap m
  obtain ⟨I,hI,hSub,hF,δ,hδ,gap,p,hp,hp₀,start,evolve⟩ :=
    solve A (hcap.trans (min_le_left ..)) hFlow hLift
  have hσ : 0 < τ/2 := by positivity
  have hστ : τ/2 < τ := by linarith only [hτ]
  have hTσ : T ≤ τ/2 := by linarith only [hτ,hT.2]
  obtain ⟨n,P,g,G,hg,hG,packet,M,D,hD,flow⟩ := evolve hσ hστ m
  let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
  have date := hr B hB A
  have h0 (θ) (hθ : θ ∈ closedBall y B.r) : (θ,0) ∈ I :=
    hSub ⟨hθ,neg_lt_zero.mpr hτ,hτ⟩
  have initial := stationWaveInitialFrame B hτ F.base hLift hRadius hI h0 hp hp₀ hg
  have size (θ) (hθ : θ ∈ closedBall y B.r) : xNorm 6 (energyData c (B.z θ)) < q :=
    (A.small.size θ hθ).trans_le (hcap.trans (min_le_right ..))
  refine ⟨I,p,n,g,G,hI,hSub,hF,hG,hp,⟨P,hg⟩,⟨δ,hδ,?_⟩,initial,
    ⟨M,D,hD,flow⟩,low B size hσ.le W packet,?_⟩
  · intro θ hθ s hs u hu
    obtain ⟨ht,hy⟩ := (date θ hθ).2 s hs u hu
    exact ⟨ht.trans hT.2,hy,gap θ hθ s hs u hu⟩
  intro N L hL
  let K := closedBall y B.r ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall ..).prod isCompact_Icc
  have hKI : K ⊆ I :=
    fun w hw => hSub ⟨hw.1,abs_lt.mp ((abs_le.mpr hw.2).trans_lt hστ)⟩
  obtain ⟨C,hC,echo⟩ := flight_frame_time_echo hI hK hKI hF hG hV hT.1 hTσ hR hD m M N hL
  refine ⟨C,hC,?_⟩
  filter_upwards [echo] with l test
  intro θ hθ s hs u hu v hv
  obtain ⟨ht,hy⟩ := (date θ hθ).2 s hs u hu
  obtain ⟨hFrame,hFlow⟩ := flow θ hθ
  obtain ⟨hW,_,symm,_⟩ := hFrame 0 (by simpa using hσ.le)
  apply test θ (date θ hθ).1 hFlow hW (start θ hθ) symm _ ht
  · intro t h
    refine ⟨hθ,abs_le.mp ((abs_add_le _ t).trans ?_)⟩
    linarith only [ht,abs_le.mpr h,hT.2]
  · rw [norm_smul,hv,mul_one,Real.norm_eq_abs]
    exact hy

end QG.Scalar.Fields
