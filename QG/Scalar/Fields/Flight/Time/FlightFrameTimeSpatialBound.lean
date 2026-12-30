import QG.Scalar.Fields.Flight.Time.FlightFrameTimeDirection
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFieldRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMetricJet
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScalarRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSpatialRate

/-! Uniform excluded moments on the two actual inverse arrivals.
The seed size precedes the optical boxes, cutoff and decay order. -/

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

local notation "Poly" => MvPolynomial Axis ℂ

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
open Records


local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Place" => Param × ℝ × Space3

theorem flight_frame_time_spatial (F : EinsteinFlow c) (hτ : 0 < τ)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∃ cap₀ > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ}
      {b : ℝ} {center : Param} {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O Q},
    StationOpticalPair B (2*b) ε cap O Q → cap ≤ cap₀ →
    ∀ {T : ℝ}, T ∈ Ioc 0 b → ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 T →
    ∀ j : ℕ, ∃ m : ℕ, ∀ {I : Set (Time)} {p : Time → Function3} {n : ℕ}
      {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    FlightFrameTimeSpatial B Q T ψ
      (fun θ => flightFrameTimeUndo p (pilotGrazingCorrections g) θ 0) j := by
  obtain ⟨c₁,h₁,probes⟩ := flight_frame_time_probes F hτ hU hV hVU
  obtain ⟨c₂,h₂,read⟩ := flight_frame_time_spatial_rate F hτ
  obtain ⟨c₃,h₃,metric⟩ := flight_frame_time_direction F hτ
  refine ⟨min c₁ (min c₂ c₃),lt_min h₁ (lt_min h₂ h₃),?_⟩
  intro χ hχ b center B ε cap O Q A hCap T hT ψ hψ hsupp j
  obtain ⟨hcap₁,hcap⟩ := le_min_iff.mp hCap
  obtain ⟨hcap₂,hcap₃⟩ := le_min_iff.mp hcap
  let y := fun t : Time => F.flow (energyData c (seedLabel c χ t.1)) t.2
  obtain ⟨I,hI,hDI,hy,hc,test⟩ := probes A hcap₁ hFlow hLift
  obtain ⟨m,S,hS,ρ,hρ,est⟩ := flight_frame_time_scalar_rate (V := V) F hτ A hT j hI hDI hy hc
  refine ⟨m,?_⟩
  intro U p n g G h
  refine read B (fun θ hθ => (A.small.size θ hθ).trans_le hcap₂) h
    hT.1 hψ hsupp hS hρ ?_
  intro M hM
  obtain ⟨δ,hδ,rate⟩ := est h (test h) M hM
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk arrival
  let K := flightFrameTimePlaces (closedBall center B.r) b
  let J := flightFrameTimeTrack Q
  let d (p : Place × ℝ) := (p.1.1,(J p).1)
  let z (p : Place × ℝ) := (J p).2
  let φ (x : Ξ) (t : ℝ) : ℂ := fourier (k x) (t : AddCircle T)
  let v (f : Ξ → Label) (x : Ξ) (t : ℝ) := F.tangent (energyData c (B.z (q x).1))
    (energyData c (f x)) (J (q x,t)).1
  obtain ⟨_,track⟩ := h.track hτ A hT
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
  have hMetric := flight_frame_time_metric_jet F.base hI hy hc hq hT.1 hMap hd hz (v w) (v u)
    hw hu φ (rate q s k w u hq hs hk arrival)
  apply h.field_rate hτ A hLift hRadius hT j q s k w u
    (fun x => one_le_two.trans (hS.trans (hs x))) hq
  intro i a
  refine (hMetric i a).congr hT.1 ?_
  intro x t ht₀ r
  have hEntry (f : Ξ → Label) :
      flightFrameTimeMetric e (B.z (q x).1) (f x) ((J (q x,t)).1,r) =
        sliceChartMetricTangent c
          (coordinates 2 (y (d (q x,t))),F.base.w (coordinates 2 (y (d (q x,t)))))
          (stationarySliceChartDirection F.base (y (d (q x,t))) (v f x t)) r := by
    have hdate : |(J (q x,t)).1| < τ := (ht x t ht₀).trans (by linarith only [hτ])
    have hsmall := (A.small.size (q x).1 (hq x).1).trans_le hcap₃
    have hEq : y (d (q x,t)) = F.flow (energyData c (B.z (q x).1)) (J (q x,t)).1 := by
      rw [B.label _ (B.covers (hq x).1)]
    rw [hEq]
    exact metric hFlow hLift hRadius hsmall (B.D (q x).1) (B.slab _) (f x)
      _ hdate r
  exact congrArg₂ (fun (l r : Matrix Index Index ℝ) =>
    (l i a.succ : ℂ) + Complex.I * (r i a.succ : ℂ)) (hEntry w).symm (hEntry u).symm

end QG.Scalar.Fields
