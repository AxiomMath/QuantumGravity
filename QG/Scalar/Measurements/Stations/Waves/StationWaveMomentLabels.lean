import QG.Scalar.Measurements.Stations.Waves.StationWaveStrongPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveSliceUnique

/-! Supply the two approximating sequences on the actual logarithmic slice. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

/-- The ordered inverse images have order-eight representatives. One
choice of annular labels works in amplitude and order-seven energy,
simultaneously for every time cutoff, radius and angular projection. -/
theorem stationWaveMomentLabels (hτ : 0 < τ) (hθ : θ ∈ closedBall center B.r)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {D K : ℝ} {Y : FrameOp} {q : List Factor}
    (hY : FlightFrameSlice B θ D Y) (hq : ∀ d ∈ q, FlightFrameFactor b K d)
    {z : Amp} (hz : Annular z) :
    let v := stationWaveUndo Y q
    let y := amplitudePoint hz.1
    ∃ (f g : Amp) (hf : Amplitude f) (hg : Amplitude g),
      X 8 f ∧ X 8 g ∧ amplitudePoint hf = v y ∧ amplitudePoint hg = v (Complex.I • y) ∧
      ∃ w u : ℕ → Label,
        (∀ j, Annular (amplitude c.hbar (w j)) ∧ Annular (amplitude c.hbar (u j))) ∧
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (w j))) atTop (𝓝 (v y)) ∧
        Tendsto (fun j => amplitudePoint (amplitude_valid c.quantum (u j))) atTop
          (𝓝 (v (Complex.I • y))) ∧
        Tendsto (fun j => xNorm 7 (energyData c (w j) - toEnergy c f)) atTop (𝓝 0) ∧
        Tendsto (fun j => xNorm 7 (energyData c (u j) - toEnergy c g)) atTop (𝓝 0) := by
  intro v y
  obtain ⟨_,_,_,_,slice⟩ := flight_frame_leading B hτ E hLift hRadius
  obtain ⟨A,_,hA,factor,_⟩ := slice θ hθ
  have he := stationWaveSlice_unique hA hY
  rw [he] at factor
  obtain ⟨_,_,_,_,_,_,_,_,part⟩ := hY
  have both := stationWaveStrongPair c B.spans.1 factor part hq hz
  obtain ⟨f,hf,hf₈,ef,w,hw,h₁,h₂⟩ := both y (Set.mem_insert ..)
  obtain ⟨g,hg,hg₈,eg,u,hu,h₃,h₄⟩ := both (Complex.I • y)
    (mem_insert_of_mem _ (mem_singleton _))
  exact ⟨f,g,hf,hg,hf₈,hg₈,ef,eg,w,u,fun j => ⟨hw j,hu j⟩,h₁,h₃,h₂,h₄⟩

end QG.Scalar.Measurements.Stations
