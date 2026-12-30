import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox
import QG.Scalar.Fields.Flight.Screen.FlightFrameProduct

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields QG.Scalar.Geometry

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

/-- Undo the ordered frame corrections and the leading exponential at weight order eight. -/
theorem stationWaveStrongUndo {b K M : ℝ} {A : FrameOp} {q : List Factor}
    (hA : FlightFrameFactor b M (A,A)) (hAA : flightFramePart (A,A) = A)
    (hq : ∀ d ∈ q, FlightFrameFactor b K d)
    {f : Amp} (hf : Amplitude f)
    (h8 : Amplitude (weightedAmp f (fun k => (1+b*‖k‖)^8))) :
    ∃ g : Amp, ∃ hg : Amplitude g,
      amplitudePoint hg = stationWaveUndo A q (amplitudePoint hf) ∧
      Amplitude (weightedAmp g (fun k => (1+b*‖k‖)^8)) := by
  obtain ⟨T, hT, _, hProduct⟩ := flight_frame_product q hq
  obtain ⟨hu, hFold⟩ := (hProduct hf).2
  have hWeighted := (hT.inverse 8 (by decide) le_rfl hf h8).1
  obtain ⟨U, hU, _, hLeading⟩ := flight_frame_factor hA
  obtain ⟨hg, hExp⟩ := (hLeading hu).2
  refine ⟨U.inverse (T.inverse f), hg, ?_,
    (hU.inverse 8 (by decide) le_rfl hu hWeighted).1⟩
  rw [hExp, hAA, hFold, stationWaveUndo]

end QG.Scalar.Measurements.Stations
