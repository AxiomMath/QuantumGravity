import QG.Scalar.Measurements.Stations.Waves.StationWaveSmooth
import QG.Scalar.Measurements.Stations.Waves.StationWaveSliceUnique

/-! Transfer the smooth wave tests between presentations of one physical slice. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Canonical.Stations Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {p : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- The loaded signal and leading operator agree for the two presentations. -/
theorem StationWaveSmoothBounds.congr
    {A : StationOpticalPair B (2*b) ε cap O Q} {θ : Param} (hθ : θ ∈ closedBall p B.r)
    {u v u' v' : QuotientPoint → ℝ} {W W' : Label → ModeIndex → QuotientPoint → ℝ}
    (h : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    (h' : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u' v' W')
    {χ₀ : QuotientPoint → ℝ} (hw : StationWaveWindow 0 l (2*b) χ₀)
    {D D' : ℝ} {Y Y' : FrameOp} (hy : FlightFrameSlice B θ D Y) (hy' : FlightFrameSlice B θ D' Y')
    {n : ℕ} {K M δ : ℝ} (corr : StationWaveSmoothBounds c b l W χ₀ Y n K M δ) :
    StationWaveSmoothBounds c b l W' χ₀ Y' n K M δ := by
  have hY : Y = Y' := stationWaveSlice_unique hy hy'
  subst Y'
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  have hb := B.spans.1
  have hε : 2*b < ε := by linarith only [hb,A.lengths.2]
  obtain ⟨q,hq,hFactor,hTests⟩ := corr
  refine ⟨q,hq,hFactor,?_⟩
  intro i hi f hf hs
  have hSignal :
      (fun w => stationWaveSignal l χ₀ (W w i.1) i.2 f) =
      (fun w => stationWaveSignal l χ₀ (W' w i.1) i.2 f) := by
    funext w
    unfold stationWaveSignal
    rw [flight_optical_load S (neg_lt_zero.mpr hb) hε h h' hw w hi]
  dsimp only
  rw [← hSignal]
  exact hTests i hi f hf hs

end QG.Scalar.Measurements.Stations
