import QG.Scalar.Measurements.Stations.Waves.StationWaveMarchColumn
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchState
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLogOp
import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

/-! The initial real pair on the complex incident column and uniqueness on physical labels. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry

open private stationWave_label_dense from QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology Fields.frameTangentTopology

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveInitialColumn {c : Constants} {N : ℕ} (F : EinsteinFlow c) (χ : Test)
    (a : Param → List (ℝ → Factor)) (U : Out) (V : In)
    (hVU : ∀ u : amplitudeSpace, V (U u) = u)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (p : Time → Function3) (θ : Param) (l : ℝ) (Z : amplitudeSpace →L[ℝ] Radial)
    (u : amplitudeSpace) :
    let v := pilotGrazingMarchState F χ a V G p (θ,0) l
    let w := stationWaveUndo (pilotGrazingLogOp (p (θ,0))) ((a θ).map (fun f => f 0))
    Z (v (U u)).1 + Complex.I • Z (v (Complex.I • U u)).1 =
      Z (w u) + Complex.I • Z (w (Complex.I • u)) := by
  have hIU : V (Complex.I • U u) = Complex.I • u := by
    rw [← U.map_smul Complex.I u, hVU]
  dsimp only
  simp only [stationWaveMarchColumn, hVU, hIU]

theorem stationWaveTimeUnique {c : Constants}
    {Z Z' : amplitudeSpace →L[ℝ] Radial}
    (h : ∀ w : Label, Z (amplitudePoint (amplitude_valid c.quantum w)) =
      Z' (amplitudePoint (amplitude_valid c.quantum w))) : Z = Z' := by
  apply ContinuousLinearMap.ext
  exact congrFun ((stationWave_label_dense c).equalizer Z.continuous Z'.continuous (funext h))

end QG.Scalar.Measurements.Stations
