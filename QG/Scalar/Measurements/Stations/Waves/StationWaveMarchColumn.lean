import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingMarchState
import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp

/-! The position of the coupled tangent column is the ordered inverse frame product. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry

open private frame_exp_intertwines from QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology Fields.frameTangentTopology

variable {c : Constants}

local notation "Time" => Param × ℝ
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

theorem stationWaveMarchColumn {N : ℕ} (F : EinsteinFlow c) (χ : Test)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (p : Time → Function3) (t : Time) (l : ℝ) (u : Slots) :
    (pilotGrazingMarchState F χ a V G p t l u).1 =
      stationWaveUndo (pilotGrazingLogOp (p t)) ((a t.1).map (fun f => f t.2)) (V u) := by
  have hProject (A B : FrameOp) (z : amplitudeSpace × amplitudeSpace) :
      (NormedSpace.exp (flightFrameTangentOp A B) z).1 = NormedSpace.exp A z.1 :=
    frame_exp_intertwines (ContinuousLinearMap.fst ℝ amplitudeSpace amplitudeSpace)
      (flightFrameTangentOp A B) A (fun _ => rfl) z
  let d := fun q : ℝ → Factor => (deriv (fun s => (q s).1) t.2,deriv (fun s => (q s).2) t.2)
  let T := fun q : ℝ → Factor => flightFrameTangentOp (-flightFramePart (q t.2)) (-flightFramePart (d q))
  have hFold (q : List (ℝ → Factor)) (z : amplitudeSpace × amplitudeSpace) :
      (q.foldl (fun z f => NormedSpace.exp (T f) z) z).1 =
        (q.map (fun f => f t.2)).foldl (fun v f => NormedSpace.exp (-flightFramePart f) v) z.1 := by
    induction q generalizing z with
    | nil => rfl
    | cons f q ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih, hProject]
  unfold pilotGrazingMarchState stationWaveUndo
  rw [hProject, hFold]

end QG.Scalar.Measurements.Stations
