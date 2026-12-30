import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTrackRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSpectrumRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetAxes

/-! Select one correction order and tolerance for all the free
and stationary scalar entries and their first spatial derivatives.
Only after this choice is the common optical frame instantiated. -/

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

theorem flight_frame_ward_scalar_rate (F : EinsteinFlow c)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) (j : ℕ)
    {y : Time → Amp} {J' : Set (Time)} (hJ' : IsOpen J') :
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    D ⊆ J' →
    (∀ t ∈ J', inBall F.base.radius (y t) ∧ SmoothEnergy (y t)) →
    (∀ n, ContDiffOn ℝ ∞ (coordinates n ∘ y) J') →
    ∃ m : ℕ, ∃ S ≥ (2:ℝ), ∃ ρ : ℝ → ℝ, (∀ s ≥ S, ρ s ∈ Ioc 0 1) ∧
    ∀ {I : Set (Time)} {p : Time → Function3} {n : ℕ}
      {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    FlightFrameTimeProbes F D y V W →
    ∀ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x) (s x) (ρ (s x)) (w x) (u x)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (ρ (s x)) (w x) (u x)) →
      let J := flightFrameTimeTrack Q
      let d := fun x t => ((q x).1,(J (q x,t)).1)
      let v := fun (f : Ξ → Label) x t => F.tangent (energyData c (B.z (q x).1))
        (energyData c (f x)) (J (q x,t)).1
      let φ := fun x (t : ℝ) => (fourier (k x) (t : AddCircle T) : ℂ)
      ∀ i : Config,
        let f := fun h x t => flightFrameTimeValue F.base i (y (d x t)) (v h x t)
        FlightFrameTimeJetRate K q s T j (fun p => (J p).2) φ (fun x t r =>
          (f w x t r : ℂ) + Complex.I * (f u x t r : ℂ)) := by
  intro D K hDJ hy hc
  have hD : IsCompact D := (isCompact_closedBall ..).prod isCompact_Icc
  choose n₀ observe using fun i : Config =>
    flight_frame_time_spectrum_rate F.base hJ' hD hDJ hy hc i j hT.1
  let n₁ := Finset.univ.sup n₀
  obtain ⟨m,ρ,S,L,budget⟩ := flight_frame_time_budget n₁ j
  have hρ : ∀ s ≥ S, ρ s ∈ Ioc 0 1 := fun s hs => (budget.2.2 s hs).1
  refine ⟨m,S,budget.1,ρ,hρ,?_⟩
  intro I p n g G h W probes M hM
  obtain ⟨δ,hδ,high⟩ := h.track_rate_band hτ A hT hM j hρ
    (fun t ht => (hy t (hDJ ht)).1) ((hc 2).continuousOn.mono hDJ) probes
  obtain ⟨hK,track⟩ := h.track hτ A hT
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk arrival J d v φ i f
  have hTrack (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) := track (q x,t) ⟨hq x,ht⟩
  have hd (x : Ξ) : MapsTo (d x) (Icc 0 T) D := fun t ht => (hTrack x t ht).2.2.2.2.2
  have hJ (x : Ξ) : ContinuousOn (fun t => J (q x,t)) (Icc 0 T) :=
    fun t ht => (hTrack x t ht).2.2.1.continuousAt.continuousWithinAt
  have hdc (x : Ξ) : ContinuousOn (d x) (Icc 0 T) := continuousOn_const.prodMk (hJ x).fst
  have hφ (x : Ξ) : ContinuousOn (φ x) (Icc 0 T) :=
    ((map_continuous (fourier (k x))).comp (AddCircle.continuous_mk' T)).continuousOn
  have hφ₁ (x : Ξ) (t : ℝ) : ‖φ x t‖ = 1 := Circle.norm_coe _
  have hTime (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) : |(J (q x,t)).1| ≤ τ/4 :=
    (hTrack x t ht).2.2.2.2.1.le
  have data (a : Ξ → Label) (ha : ∀ x, FlightFrameTimeArrivalPath F (energyData c (B.z (q x).1))
      τ j M (s x) (ρ (s x)) (a x)) (x : Ξ) :
      ContinuousOn (coordinates 2 ∘ v a x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, AmpCore c (v a x t) ∧ xNorm 17 (v a x t) ≤ M * (s x)^36 ∧
        normAmp (weightedAmp (toAmp c (v a x t)) (fun k => (ScalarModel.bracket k)⁻¹ ^ (j+2))) ≤
          M * (ρ (s x) + ((s x)⁻¹)^(2*(j+1))) := by
    refine ⟨(ha x).2.2.1.comp (hJ x).fst fun t ht => abs_le.mp (hTime x t ht),?_⟩
    intro t ht
    obtain ⟨hv,_,hb⟩ := (ha x).2.2.2 _ (hTime x t ht)
    exact ⟨hv,hb⟩
  have hw := data w (fun x => (arrival x).2.2.2.1)
  have hu := data u (fun x => (arrival x).2.2.2.2.1)
  have hDiff (a : Ξ → Label) (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T)
      (ha : AmpCore c (v a x t)) : DifferentiableAt ℝ (f a x t) (J (q x,t)).2 := by
    obtain ⟨hy₀,hy₁⟩ := hy _ (hDJ (hd x ht))
    exact (flight_frame_time_value_smooth F.base hy₀ hy₁ ha.1 i).differentiable
      (by simp) _
  refine FlightFrameTimeJetRate.of_axes hq hT.1 (f w) (f u)
    (fun x t ht => hDiff w x t ht ((hw x).2 t ht).1)
    (fun x t ht => hDiff u x t ht ((hu x).2 t ht).1) ?_
  intro a
  have hn : n₀ i ≤ n₁ := Finset.le_sup (f := n₀) (Finset.mem_univ i)
  exact observe i hn budget hK hq hs hM d (v w) (v u) (fun x t => (J (q x,t)).2)
    φ hd hdc (fun x => (hJ x).snd) hφ hφ₁ hw hu a
      (high q s k w u hq hs hk arrival i)

theorem flight_frame_time_scalar_rate (F : EinsteinFlow c)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) (j : ℕ)
    {y : Time → Amp} {J' : Set (Time)} (hJ' : IsOpen J') :
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    D ⊆ J' →
    (∀ t ∈ J', inBall F.base.radius (y t) ∧ SmoothEnergy (y t)) →
    (∀ n, ContDiffOn ℝ ∞ (coordinates n ∘ y) J') →
    ∃ m : ℕ, ∃ S ≥ (2:ℝ), ∃ ρ : ℝ → ℝ, (∀ s ≥ S, ρ s ∈ Ioc 0 1) ∧
    ∀ {I : Set (Time)} {p : Time → Function3} {n : ℕ}
      {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    FlightFrameTimeProbes F D y V W →
    ∀ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (ρ (s x)) (w x) (u x)) →
      let J := flightFrameTimeTrack Q
      let d := fun x t => ((q x).1,(J (q x,t)).1)
      let v := fun (f : Ξ → Label) x t => F.tangent (energyData c (B.z (q x).1))
        (energyData c (f x)) (J (q x,t)).1
      let φ := fun x (t : ℝ) => (fourier (k x) (t : AddCircle T) : ℂ)
      ∀ i : Config,
        let f := fun h x t => flightFrameTimeValue F.base i (y (d x t)) (v h x t)
        FlightFrameTimeJetRate K q s T j (fun p => (J p).2) φ (fun x t r =>
          (f w x t r : ℂ) + Complex.I * (f u x t r : ℂ)) := by
  intro D K hDJ hy hc
  obtain ⟨m,S,hS,ρ,hρ,rate⟩ := flight_frame_ward_scalar_rate F hτ A hT j hJ' hDJ hy hc (V := V)
  refine ⟨m,S,hS,ρ,hρ,?_⟩
  intro I p n g G h W probes M hM
  obtain ⟨δ,hδ,bound⟩ := rate h probes M hM
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk
  exact bound q s k w u hq hs (fun x => Or.inl (hk x))

end QG.Scalar.Fields
