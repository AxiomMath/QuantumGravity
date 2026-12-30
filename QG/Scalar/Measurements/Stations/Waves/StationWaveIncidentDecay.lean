import QG.Scalar.Measurements.Stations.Waves.StationWavePacketDecay
import QG.Scalar.Measurements.Stations.Waves.StationWaveSlotDense
import QG.Scalar.Measurements.Stations.Waves.StationWaveSlotScreen

/-! It suffices to test the actual ordered product on smooth, screened incident packets. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {center θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {B : SeedBox e hχ b τ center} {J : Set ℝ} {ψ : ℝ → ℝ}

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

open scoped Classical

attribute [local instance] flightFrameTopology

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Mat" => Matrix Component Component ℂ

/-- Localized smooth inputs, with the actual frame at time zero.
The price is in the physical amplitude norm. -/
def StationWaveIncidentDecay (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (l : ℝ) (ψ : ℝ → ℝ)
    (a : Param → List (ℝ → Factor)) (p : Time → Function3) : Prop :=
  ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ θ ∈ closedBall center B.r,
    ∀ i : ModeIndex × ℤ, i.1.type = .odd →
    ∀ s ≥ (2:ℝ), ∀ r : Space3, ‖r‖ = 1 →
    (0 ≤ i.2 ∨ |Records.dialCenteredFreq l i.2| < δ*(1+s^2)) →
    ∀ z : Amp, ∀ hz : Annular z, tsupport z ⊆ ball (s^2 • r) 10 →
      let v := stationWaveUndo (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0))
      let Z := stationWaveObserver B Q l ψ θ i
      let y := amplitudePoint hz.1
      ‖Z (v y) + Complex.I • Z (v (Complex.I • y))‖ ≤
        M * normAmp z / (1+s^2+((i.1.degree:ℝ)+|(i.2:ℝ)|))^15

theorem StationWaveIncidentDecay.packets {a : Param → List (ℝ → Factor)} {p : Time → Function3}
    (h : StationWaveIncidentDecay B Q l ψ a p)
    (F : EinsteinFlow c) {V : In}
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun j => v j k))
    {N : ℕ} (G : Component → Component → Fin (N+1) → Time → Symbol) :
    StationWavePacketDecay F B Q l ψ a V G p := by
  obtain ⟨M,hM,δ,hδ,tests⟩ := h
  refine ⟨M,hM,δ,hδ,?_⟩
  intro θ hθ i hi s hs r hr sign j f support _ v Z y
  obtain ⟨T,hT⟩ := stationWaveSlotOp F χ a V G p (θ,0) Z j
  have value : T f = Z (v y).1 + Complex.I • Z (v (Complex.I • y)).1 := hT s f
  let D := ball (s^2 • r) 10 \ ({0} : Set Space3)
  have hD : IsOpen D := isOpen_ball.sdiff isClosed_singleton
  have inside : ∀ᵐ k ∂volume, f k ≠ 0 → k ∈ D := by
    filter_upwards [support, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk ne
    intro hfk
    refine ⟨?_,ne⟩
    rw [mem_ball,dist_eq_norm]
    exact (hk hfk).trans_lt (by norm_num)
  rw [← value, ← div_mul_eq_mul_div]
  refine stationWaveSlotDense hD ?_ f inside
  intro u g hu hg hc hS
  have hz : 0 ∉ tsupport g := fun h => (hS h).2 (mem_singleton 0)
  obtain ⟨ann,proj,sub,cost⟩ := stationWaveSlotScreen V hV j hu hg hc hz
  have test := tests θ hθ i hi s hs r hr sign _ ann (fun _ hk => (hS (sub hk)).1)
  rw [hT s u,stationWaveMarchColumn,stationWaveMarchColumn,map_smul,proj]
  rw [div_mul_eq_mul_div]
  exact test.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cost hM) (by positivity))

end QG.Scalar.Measurements.Stations
