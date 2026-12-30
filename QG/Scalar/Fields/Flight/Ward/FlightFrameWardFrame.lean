import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScreen
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighInverse
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
import QG.Scalar.Measurements.Stations.Waves.StationWaveSliceUnique

/-! The physical inverse at time zero and its action on all energy weights. -/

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
set_option maxHeartbeats 2400000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}

theorem FlightFrameTimeScreen.ward_frame (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    ∃ R ≥ (1:ℝ), ∀ θ ∈ closedBall center B.r, ∃ T : Tangent,
      StationWaveFrame b R T ∧ StationWaveFrame b R (tangentInv T) ∧
      (∀ {f : Amp} (hf : Amplitude f), ∃ v : Amplitude (T.inverse f),
        amplitudePoint v = W θ 0 (amplitudePoint hf)) ∧
      ∀ {f : Amp}, Amplitude f →
        (∀ i : ℕ, Amplitude (weightedAmp f (fun k => flightFrameOffset 2 0 k ^ i))) →
        SmoothEnergy (T.inverse f) := by
  intro W
  obtain ⟨hI, hsub, _, _, hp, ⟨P,hg⟩, _, ⟨d,_,K,_,initial⟩, ⟨M,D,hD,flow⟩, _, _⟩ := h
  let S : Set Time := closedBall center B.r ×ˢ ({0} : Set ℝ)
  have hS : IsCompact S := (isCompact_closedBall ..).prod isCompact_singleton
  have hSI : S ⊆ I := fun t ht => hsub ⟨ht.1, by
    rw [mem_singleton_iff.mp ht.2]
    exact ⟨neg_lt_zero.mpr hτ, hτ⟩⟩
  obtain ⟨R, _, hR, E, _, physical⟩ := flight_frame_physical B hτ F.base hLift hRadius n K 1
  refine ⟨R, hR, ?_⟩
  intro θ hθ
  let q := (pilotGrazingCorrections g θ).map fun f => f 0
  obtain ⟨hSlice, hLength, hFactors⟩ := initial θ hθ
  obtain ⟨A, hA, realize⟩ := physical θ hθ
  have hLead : A = pilotGrazingLogOp (p (θ,0)) := stationWaveSlice_unique hA hSlice
  obtain ⟨T, hT, hTInv, hBoth⟩ := realize q hLength hFactors
  have hZero : |(0:ℝ)| ≤ τ/2 := by simpa only [abs_zero] using (half_pos hτ).le
  have hUndo (u : amplitudeSpace) :
      W θ 0 u = stationWaveUndo (pilotGrazingLogOp (p (θ,0))) q u :=
    ((flow θ hθ).1 0 hZero).2.1 u
  have hApply {f : Amp} (hf : Amplitude f) :
      ∃ v : Amplitude (T.inverse f), amplitudePoint v = W θ 0 (amplitudePoint hf) := by
    obtain ⟨v,hv⟩ := (hBoth hf).2
    refine ⟨v, ?_⟩
    rw [hUndo, stationWaveUndo, ← hLead]
    exact hv
  refine ⟨T, hT, hTInv, hApply, ?_⟩
  intro f hf hWeighted i
  obtain ⟨v,hv⟩ := hApply hf
  obtain ⟨_,_,estimate⟩ := flight_frame_time_high_inverse hI hS hSI hp hg i
  have hWeight := (estimate (θ,0) ⟨hθ, mem_singleton _⟩ hf v hv (hWeighted i)).1
  obtain ⟨_,_,_,lift⟩ := flight_frame_time_high_weight i
  exact (lift hWeight).1

end QG.Scalar.Fields
