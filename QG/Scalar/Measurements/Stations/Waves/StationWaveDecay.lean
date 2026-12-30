import QG.Scalar.Measurements.Stations.Waves.StationWaveObserver
import QG.Scalar.Measurements.Stations.Waves.StationWaveInitialFrame
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnBounds
import QG.Scalar.Measurements.Stations.Waves.StationTemporalMenus

/-! Apply the two real columns of the actual ordered tangent to every smooth time test. -/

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

attribute [local instance] flightFrameTopology

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Mat" => Matrix Component Component ℂ

/-- The two initial positions give the polarized time test at the
forbidden sign and on a strictly separated shell. The scale in the
initial position is immaterial by `stationWaveMarchColumn`. -/
def StationWaveDecay {N : ℕ} (F : EinsteinFlow c) (B : SeedBox e hχ b τ center)
    (Q : Param × QuotientPoint → QuotientPoint) (l : ℝ) (ψ : ℝ → ℝ)
    (a : Param → List (ℝ → Factor)) (U : Out) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol) (p : Time → Function3) : Prop :=
  ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ), ∀ θ ∈ closedBall center B.r,
    let v := pilotGrazingMarchState F χ a V G p (θ,0) 2
    ∀ i : ModeIndex × ℤ, i.1.type = .odd →
    ∀ H : ℝ, 1 ≤ H → ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
    ((0 ≤ i.2 ∧ H = 1) ∨ (|Records.dialCenteredFreq l i.2| < δ*H ∧
      ∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H)) →
    let Z := stationWaveObserver B Q l ψ θ i
    let u := U (amplitudePoint hz.1)
    ‖Z (v u).1 + Complex.I • Z (v (Complex.I • u)).1‖ ≤
      2*M/(1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13

theorem StationWaveDecay.temporal (A : StationOpticalPair B (2*b) ε cap O Q)
    {C : ℝ} (W : ∀ θ ∈ closedBall center B.r, Inverse modes (B.D θ) true C)
    (W₁ : ∀ θ ∈ closedBall center A.large.r, Inverse modes (A.large.D θ) true C)
    (hW : ∀ θ hθ, StationWaveReading (W θ hθ) (stationProbeFace (B.D θ)))
    (hW₁ : ∀ θ hθ, StationWaveReading (W₁ θ hθ) (stationProbeFace (A.large.D θ)))
    (hl : 0 < l) (hd : l < b) (hψ : StationTimeCutoff J l ψ)
    {F : EinsteinFlow c} (hτ : 0 < τ) (hLift : e.lift = F.base.lift)
    (hRadius : e.radius ≤ F.base.radius) {U : Out} {V : In} (hVU : ∀ u, V (U u) = u)
    {I : Set (Time)} (hI : IsOpen I) (ht : ∀ θ ∈ closedBall center B.r, (θ,0) ∈ I)
    {p : Time → Function3} (hp : FlightFrameCoefficient I p)
    (he : ∀ θ ∈ closedBall center B.r, ∀ z : Space3, z ≠ 0 →
      p (θ,0) z = Real.log ((B.A θ).ψ (0,‖z‖)^4))
    {n : ℕ} {P : Fin n → Time → Space3 → Space3 → Mat}
    {g : Fin n → Param → ℝ → Factor}
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {N : ℕ} {G : Component → Component → Fin (N+1) → Time → Symbol}
    (decay : StationWaveDecay F B Q l ψ (pilotGrazingCorrections g) U V G p) :
    StationTemporalEstimate B Q l ψ := by
  obtain ⟨M,hM,δ,hδ,tests⟩ := decay
  obtain ⟨D,_,K,_,initial⟩ :=
    stationWaveInitialFrame B hτ F.base hLift hRadius hI ht hp he hg
  obtain ⟨_,_,family⟩ := A.timeFamily
  refine ⟨n,K,M,hM,δ,hδ,?_⟩
  intro θ hθ
  obtain ⟨u,v,Y,_,wave,ward⟩ := family θ hθ
  obtain ⟨slice,hq,hf⟩ := initial θ hθ
  have hθ' : θ ∈ closedBall center A.large.r := by rw [A.same]; exact hθ
  let Z := stationWaveObserver B Q l ψ θ
  have read (i : ModeIndex × ℤ) (hi : i.1.type = .odd) :=
    (A.observer hθ (W θ hθ) (W₁ θ hθ') (hW θ hθ) (hW₁ θ hθ') hl hd hψ ward i hi (Z i)).mp rfl
  refine ⟨D,_,u,v,Y,slice,ward,wave.columnBounds hl hd hψ.1.continuous Z read _ hq hf ?_⟩
  intro i hi H hH z hz hu test
  have eq := stationWaveInitialColumn F χ (pilotGrazingCorrections g) U V hVU G p θ 2
    (Z i) (amplitudePoint hz.1)
  exact (congrArg norm eq.symm).trans_le (tests θ hθ i hi H hH z hz hu test)

end QG.Scalar.Measurements.Stations
