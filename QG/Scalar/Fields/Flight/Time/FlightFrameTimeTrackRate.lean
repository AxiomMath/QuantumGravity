import QG.Scalar.Fields.Flight.Time.FlightFrameTimeGradientRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeTrack
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBandObserve

/-! Test every high observation frequency at once by appending
its normalized covector to the optical parameters. -/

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

theorem FlightFrameTimeScreen.track_rate_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ)
    {y : Time → Amp} {S : ℝ} {ρ : ℝ → ℝ} (hρ : ∀ s ≥ S, ρ s ∈ Ioc 0 1) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    (∀ t ∈ D, inBall F.base.radius (y t)) →
    ContinuousOn (coordinates 2 ∘ y) D → FlightFrameTimeProbes F D y V W →
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x) (s x) (ρ (s x)) (w x) (u x)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (ρ (s x)) (w x) (u x)) →
      let J := flightFrameTimeTrack Q
      let d := fun x t => ((q x).1,(J (q x,t)).1)
      let z := fun x t => (J (q x,t)).2
      let v := fun (f : Ξ → Label) x t => F.tangent (energyData c (B.z (q x).1))
        (energyData c (f x)) (J (q x,t)).1
      let φ := fun x t => (fourier (k x) (t : AddCircle T) : ℂ)
      let H := {ξ : Space3 // 2 ≤ flightFrameTimeWidth ξ}
      let l := fun u : Ξ × H => flightFrameTimeWidth u.2.val
      let R := fun u : Ξ × H => ((ρ (s u.1) + ((l u)⁻¹)^m) / 2)⁻¹
      let P := fun u : Ξ × H => ((l u)^2)⁻¹ • u.2.val
      ∀ i : Config,
      let g := fun f x t b => flightFrameTimeGradient F.base i (y (d x t)) b
        (coordinates 2 (v f x t))
      ∀ (A : Poly) (b : Axis),
        FlightFrameTimeRate K (fun r : Ξ × H => q r.1) R T 1 (fun r t =>
          let C := flightFrameTimePrimitiveOp b (l r)
            (flightFrameTimeCarrier (l r) (z r.1 t) (P r) A)
          ((((s r.1)^36:ℝ):ℂ)*(l r:ℂ))⁻¹ * φ r.1 t *
            (⟪C,g w r.1 t b⟫_ℂ + Complex.I * ⟪C,g u r.1 t b⟫_ℂ)) := by
  intro W K D hy hc hProbe
  obtain ⟨δ,hδ,grad⟩ := h.gradient_rate_band hτ A hT hM j hy hc hProbe
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk hArrival J d z v φ H l R P i Z A₀ a
  let r : Ξ × H → View := fun x =>
    ((q x.1).1,(q x.1).2.1,(q x.1).2.2,P x)
  obtain ⟨_,_,_,hBand⟩ := flight_frame_time_band_observe none m
  have hP (x : Ξ × H) : 3/4 ≤ ‖P x‖ ∧ ‖P x‖ ≤ 1 :=
    ⟨(hBand x.2.val x.2.property).1,(hBand x.2.val x.2.property).2.1⟩
  have hr (x) : r x ∈ flightFrameTimeViews (closedBall center B.r) b :=
    ⟨(hq x.1).1,(hq x.1).2.1,(hq x.1).2.2,mem_closedBall_zero_iff.mpr
      ((hP x).2.trans one_le_two),(by norm_num : (1:ℝ)/2 ≤ 3/4).trans (hP x).1⟩
  have hR (x : Ξ × H) : 1 ≤ R x := by
    have hη := hρ (s x.1) (hs x.1)
    have hl : 1 ≤ l x := one_le_two.trans x.2.property
    have hw : ((l x)⁻¹)^m ≤ 1 := pow_le_one₀
      (inv_nonneg.mpr (zero_le_one.trans hl)) (inv_le_one_of_one_le₀ hl)
    have hη₀ := hη.1
    have hl₀ := zero_lt_one.trans_le hl
    exact one_le_inv₀ (by positivity : 0 < (ρ (s x.1) + ((l x)⁻¹)^m) / 2)
      |>.mpr (by linarith only [hη.2,hw])
  have hScale (x : Ξ × H) : ρ (s x.1) + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹ := by
    dsimp only [R]
    rw [inv_inv]
    exact le_of_eq (by ring)
  exact FlightFrameTimeRate.drop_covector (a := P)
    (grad r l (fun x => s x.1) (fun x => ρ (s x.1)) R (fun x => k x.1)
      (fun x => w x.1) (fun x => u x.1) hr (fun x => (hP x).1) (fun x => (hP x).2)
        (fun x => x.2.property) hR hScale (fun x => hk x.1) (fun x => hArrival x.1) i A₀ a)

theorem FlightFrameTimeScreen.track_rate (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ)
    {y : Time → Amp} {S : ℝ} {ρ : ℝ → ℝ} (hρ : ∀ s ≥ S, ρ s ∈ Ioc 0 1) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    (∀ t ∈ D, inBall F.base.radius (y t)) →
    ContinuousOn (coordinates 2 ∘ y) D → FlightFrameTimeProbes F D y V W →
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (ρ (s x)) (w x) (u x)) →
      let J := flightFrameTimeTrack Q
      let d := fun x t => ((q x).1,(J (q x,t)).1)
      let z := fun x t => (J (q x,t)).2
      let v := fun (f : Ξ → Label) x t => F.tangent (energyData c (B.z (q x).1))
        (energyData c (f x)) (J (q x,t)).1
      let φ := fun x t => (fourier (k x) (t : AddCircle T) : ℂ)
      let H := {ξ : Space3 // 2 ≤ flightFrameTimeWidth ξ}
      let l := fun u : Ξ × H => flightFrameTimeWidth u.2.val
      let R := fun u : Ξ × H => ((ρ (s u.1) + ((l u)⁻¹)^m) / 2)⁻¹
      let P := fun u : Ξ × H => ((l u)^2)⁻¹ • u.2.val
      ∀ i : Config,
      let g := fun f x t b => flightFrameTimeGradient F.base i (y (d x t)) b
        (coordinates 2 (v f x t))
      ∀ (A : Poly) (b : Axis),
        FlightFrameTimeRate K (fun r : Ξ × H => q r.1) R T 1 (fun r t =>
          let C := flightFrameTimePrimitiveOp b (l r)
            (flightFrameTimeCarrier (l r) (z r.1 t) (P r) A)
          ((((s r.1)^36:ℝ):ℂ)*(l r:ℂ))⁻¹ * φ r.1 t *
            (⟪C,g w r.1 t b⟫_ℂ + Complex.I * ⟪C,g u r.1 t b⟫_ℂ)) := by
  intro W K D hy hc hProbe
  obtain ⟨δ,hδ,bound⟩ := h.track_rate_band hτ A hT hM j hρ hy hc hProbe
  refine ⟨δ,hδ,?_⟩
  intro Ξ q s k w u hq hs hk
  exact bound q s k w u hq hs (fun x => Or.inl (hk x))

end QG.Scalar.Fields
