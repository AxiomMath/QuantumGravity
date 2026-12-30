import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDirection
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalarRate
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardMetricJet
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEntry
import QG.Scalar.Measurements.Stations.Variation.StationMomentumADM

/-! The excluded signed pairs for the complete physical first jet.
The coefficient test may depend smoothly on time, angle, radius and
the prior. Its norm constant is uniform on the whole testing family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}

open Records

local notation "Place" => Param × ℝ × Space3

def FlightFrameWardPacket (c : Constants) (W : FrameOp) (s η D : ℝ) (w u : Label) : Prop :=
  ∃ a : Space3, ‖a‖ = 1 ∧ ∃ z : Amp, ∃ hz : Amplitude z, normAmp z = 1 ∧
    tsupport z ⊆ ball (s^2 • a) 10 ∧
    ‖amplitudePoint (amplitude_valid c.quantum w) - W (amplitudePoint hz)‖ ≤ η ∧
    ‖amplitudePoint (amplitude_valid c.quantum u) - W (Complex.I • amplitudePoint hz)‖ ≤ η ∧
    xNorm 17 (energyData c w) ≤ D*(1+s^2)^18 ∧ xNorm 17 (energyData c u) ≤ D*(1+s^2)^18

theorem flight_frame_ward_field_rate (F : EinsteinFlow c) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ}
      {b : ℝ} {center : Param} {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
    StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
    ∀ {T : ℝ}, T ∈ Ioc 0 b → ∀ j : ℕ,
    ∃ m : ℕ, ∃ S ≥ (2:ℝ), ∃ ρ : ℝ → ℝ, (∀ s ≥ S, ρ s ∈ Ioc 0 1) ∧
    ∀ {I : Set (Time)} {p : Time → Function3} {n : ℕ}
      {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    FlightFrameWardEchoes F V B Q W m →
    ∀ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label), (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, FlightFrameWardIndex δ T (k x) (s x)) →
      (∀ x, FlightFrameWardPacket c (W (q x).1 0) (s x) (ρ (s x)) D (w x) (u x)) →
      ∀ (i : Option (Index × Index)) (a : Option ScalarModel.Four),
        FlightFrameTimeRate K q s T j (fun x t =>
          let Y := fun (f : Ξ → Label) => (flightFrameWardEntry (faceWardVariation (B.D (q x).1) (f x))
            i a (flightFrameTimeTrack Q (q x,t)) : ℂ)
          (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * ((fourier (k x) (t : AddCircle T) : ℂ) *
            (Y w + Complex.I * Y u))) := by
  obtain ⟨c₁,h₁,probes⟩ := flight_frame_time_probes F hτ hU hV hVU
  obtain ⟨c₂,h₂,read⟩ := flight_frame_time_arrivals F hτ
  obtain ⟨c₃,h₃,metric⟩ := flight_frame_ward_direction F hτ
  refine ⟨min c₁ (min c₂ c₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro χ hχ b center B ε cap O Q A hCap T hT j
  obtain ⟨hcap₁,hcap⟩ := le_min_iff.mp hCap
  obtain ⟨hcap₂,hcap₃⟩ := le_min_iff.mp hcap
  let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
  obtain ⟨I,hI,hDI,hy,hc,test⟩ := probes A hcap₁ hFlow hLift
  obtain ⟨m,S,hS,ρ,hρ,est⟩ := flight_frame_ward_scalar_rate (V := V) F hτ A hT j hI hDI hy hc
  refine ⟨m,S,hS,ρ,hρ,?_⟩
  intro U p n g G h W K echo D hD
  obtain ⟨M,hM,arrive⟩ := read B (fun θ hθ => (A.small.size θ hθ).trans_le hcap₂) h j D hD
  obtain ⟨δ,hδ,rate⟩ := est h (test h) M (zero_le_one.trans hM)
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk packet i
  have arrival (x) : FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ
      (W (q x).1 0) j M (s x) (ρ (s x)) (w x) (u x) := by
    obtain ⟨a,ha,z,hz,hn,hzS,hw,hu,hDw,hDu⟩ := packet x
    exact arrive _ (hq x).1 (hS.trans (hs x)) (hρ _ (hs x)) ha hz hn hzS _ _ hw hu hDw hDu
  have eligible (x) : FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x)
      (s x) (ρ (s x)) (w x) (u x) := by
    obtain ⟨a,ha,z,hz,hn,hzS,hw,hu,_⟩ := packet x
    exact flight_frame_ward_eligible echo (hk x) ha hz hn hzS hw hu
  let J := flightFrameTimeTrack Q
  let d (p : Place × ℝ) := (p.1.1,(J p).1)
  let z (p : Place × ℝ) := (J p).2
  let φ (x : Ξ) (t : ℝ) : ℂ := fourier (k x) (t : AddCircle T)
  let v (f : Ξ → Label) (x : Ξ) (t : ℝ) := F.tangent (energyData c (B.z (q x).1))
    (energyData c (f x)) (J (q x,t)).1
  obtain ⟨hK,track⟩ := h.track hτ A hT
  have hd (p) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ d p :=
    contDiffAt_fst.fst.prodMk (track p hp).1.fst
  have hz (p) (hp : p ∈ K ×ˢ Icc 0 T) : ContDiffAt ℝ ∞ z p := (track p hp).1.snd
  have hMap : MapsTo d (K ×ˢ Icc 0 T) I := fun p hp => hDI (track p hp).2.2.2.2.2
  have ht (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) : |(J (q x,t)).1| < τ/4 :=
    (track (q x,t) ⟨hq x,ht⟩).2.2.2.2.1
  have hw (x : Ξ) (t : ℝ) (ht₀ : t ∈ Icc 0 T) : SmoothEnergy (v w x t) :=
    ((arrival x).2.2.2.1.2.2.2 _ (ht x t ht₀).le).1.1
  have hu (x : Ξ) (t : ℝ) (ht₀ : t ∈ Icc 0 T) : SmoothEnergy (v u x t) :=
    ((arrival x).2.2.2.2.1.2.2.2 _ (ht x t ht₀).le).1.1
  let Y := fun (f : Ξ → Label) x => faceWardVariation (B.D (q x).1) (f x)
  have hDate (x t) (ht₀ : t ∈ Icc 0 T) : |(J (q x,t)).1| < τ :=
    (ht x t ht₀).trans (by linarith only [hτ])
  have smooth (f : Ξ → Label) (x t) (h₀ : t ∈ Icc 0 T) :
      ContDiffAt ℝ ∞ (flightFrameWardCoordinate (Y f x) i) (J (q x,t)) := by
    cases i with
    | none =>
      exact faceWardVariation_scalar_contDiffAt (D := B.D (q x).1) (f x)
        (show (J (q x,t)).1 ∈ (B.D (q x).1).slab by rw [B.slab]; exact abs_lt.mp (hDate x t h₀))
    | some i =>
      have hg := stationMomentum_ward (B.D (q x).1) F.base hLift hRadius (f x) i.1 i.2
      rw [B.slab] at hg
      exact hg.contDiffAt ((isOpen_Ioo.preimage continuous_fst).mem_nhds
        (abs_lt.mp (hDate x t h₀)))
  refine FlightFrameTimeJetRate.entry hK hq hT.1 (fun x => one_le_two.trans (hS.trans (hs x)))
    k (J := J) (V := flightFrameTimeVelocity Q)
    (fun p hp => (track p hp).1) (fun p hp => (track p hp).2.1)
    (fun p hp => (track p hp).2.2.2.1) (fun x t ht => (track (q x,t) ⟨hq x,ht⟩).2.2.1)
    (Y w) (Y u) i (smooth w) (smooth u) ?_
  have data := rate q s k w u hq hs eligible arrival
  have hEntry (f : Ξ → Label) (x t) (ht₀ : t ∈ Icc 0 T) (r : Space3) :
      let v₀ := stationarySliceChartDirection F.base (y (d (q x,t))) (v f x t)
      (Y f x).1 ((J (q x,t)).1,r) = sliceChartMetricTangent c
          (coordinates 2 (y (d (q x,t))),F.base.w (coordinates 2 (y (d (q x,t))))) v₀ r ∧
      (Y f x).2 ((J (q x,t)).1,r) = sliceChartScalarTangent v₀ r := by
    have hsmall := (A.small.size (q x).1 (hq x).1).trans_le hcap₃
    have hEq : y (d (q x,t)) = F.flow (energyData c (B.z (q x).1)) (J (q x,t)).1 := by
      rw [B.label _ (B.covers (hq x).1)]
    rw [hEq]
    exact metric hFlow hLift hRadius hsmall (B.D (q x).1) (B.slab _) (f x)
      _ (hDate x t ht₀) r
  cases i with
  | none =>
    refine (data (.inl sc)).congr hT.1 ?_
    intro x t ht₀ r
    simp only [flightFrameWardCoordinate,(hEntry w x t ht₀ r).2,(hEntry u x t ht₀ r).2]
    have hsc (f : Ξ → Label) (hv : SmoothEnergy (v f x t)) :
        flightFrameTimeValue F.base (.inl sc) (y (d (q x,t))) (v f x t) r =
          sliceChartScalarTangent
            (stationarySliceChartDirection F.base (y (d (q x,t))) (v f x t)) r :=
      (positionInput_apply hv sc r).trans (strongReadingScalar_eq hv r).symm
    exact congrArg₂ (fun l m : ℝ => (l:ℂ) + Complex.I * (m:ℂ))
      (hsc w (hw x t ht₀)) (hsc u (hu x t ht₀))
  | some i =>
    have hMetric := flight_frame_ward_metric_jet F.base hI hy hc hq hT.1 hMap hd hz (v w) (v u)
      hw hu φ data
    refine (hMetric i.1 i.2).congr hT.1 ?_
    intro x t ht₀ r
    exact congrArg₂ (fun (l r : Matrix Index Index ℝ) =>
      (l i.1 i.2 : ℂ) + Complex.I * (r i.1 i.2 : ℂ))
      (hEntry w x t ht₀ r).1.symm (hEntry u x t ht₀ r).1.symm

end QG.Scalar.Fields
