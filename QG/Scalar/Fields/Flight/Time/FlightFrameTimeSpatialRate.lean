import QG.Scalar.Fields.Flight.Time.FlightFrameTimeArrival
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeMomentRate

/-! Time rates on the admissible optical marks give the spatial moment estimate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric Records

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Place" => Param × ℝ × Space3

variable {c : Constants} {τ : ℝ}

theorem flight_frame_time_spatial_rate (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {Q V m I p n} {g : Fin n → Param → ℝ → Factor} {G},
    FlightFrameTimeScreen F V B Q m I p g G →
    ∀ {T : ℝ}, 0 < T → ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 T →
    ∀ {j : ℕ} {S : ℝ}, 2 ≤ S → ∀ {ρ : ℝ → ℝ}, (∀ s ≥ S, ρ s ∈ Ioc 0 1) →
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimePlaces (closedBall center B.r) b
    (∀ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → Place) (s : Ξ → ℝ) (k : Ξ → ℤ) (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, S ≤ s x) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (ρ (s x)) (w x) (u x)) →
    ∀ i : Axis, FlightFrameTimeRate K q s T j (fun x t =>
      let O := Q ((q x).1,t,(q x).2.1)
      let Z := fun f => (flightFrameTimeField e (B.z (q x).1) (f x) O i (q x).2.2 : ℂ)
      (((1+|(k x:ℝ)| : ℝ):ℂ)⁻¹) * ((fourier (k x) (t : AddCircle T) : ℂ) *
        (Z w + Complex.I * Z u)))) →
    FlightFrameTimeSpatial B Q T ψ (fun θ => W θ 0) j := by
  obtain ⟨cap, hCap, arrivals⟩ := flight_frame_time_arrivals F hτ
  refine ⟨cap, hCap, ?_⟩
  intro x e χ hχ b center B hSmall Q V m I p n g G hScreen
    T hT ψ hψ hSupp j S hS ρ hρ W K rates D hD
  obtain ⟨M, hM, arrive⟩ := arrivals B hSmall hScreen j D hD
  obtain ⟨δ, hδ, test⟩ := rates M (zero_le_one.trans hM)
  let Mark := Place × ℝ × ℤ × Label × Label
  let place (a : Mark) := a.1
  let scale (a : Mark) := a.2.1
  let freq (a : Mark) := a.2.2.1
  let left (a : Mark) := a.2.2.2.1
  let right (a : Mark) := a.2.2.2.2
  let Ξ := {a : Mark // place a ∈ K ∧ S ≤ scale a ∧
    (0 ≤ freq a ∨ |dialCenteredFreq T (freq a)| < δ*(1+(scale a)^2)) ∧
    FlightFrameTimeArrival F (energyData c (B.z (place a).1)) τ (W (place a).1 0)
      j M (scale a) (ρ (scale a)) (left a) (right a)}
  let q' (a : Ξ) := place a.val
  let s' (a : Ξ) := scale a.val
  let k' (a : Ξ) := freq a.val
  let w' (a : Ξ) := left a.val
  let u' (a : Ξ) := right a.val
  have hS' (a : Ξ) : S ≤ s' a := a.property.2.1
  have hTest := test q' s' k' w' u' (fun a => a.property.1) hS'
    (fun a => a.property.2.2.1) (fun a => a.property.2.2.2)
  obtain ⟨C, hC, moment⟩ := flight_frame_time_moment_rate (B := B) (Q := Q)
    hT hψ hSupp q' s' k' w' u' (fun a => hS.trans (hS' a)) j hTest
  refine ⟨δ, hδ, C, hC, S, hS, ?_⟩
  intro s hs ε hε
  refine ⟨ρ s, (hρ s hs).1, ?_⟩
  intro θ hθ k hk a ha z hz hn hSupport y w u _ _ hw hu hwHigh huHigh r hr i v
  have hArrival := arrive θ hθ (hS.trans hs) (hρ s hs) ha hz.1 hn hSupport
    w u hw hu hwHigh huHigh
  let a' : Ξ := ⟨((θ,r,v.val),s,k,w,u), ⟨⟨hθ,hr,v.property⟩, hs, hk, hArrival⟩⟩
  exact (moment a' i).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hε.le) (by positivity))

end QG.Scalar.Fields
