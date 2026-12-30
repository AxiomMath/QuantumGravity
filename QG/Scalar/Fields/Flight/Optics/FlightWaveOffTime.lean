import QG.Scalar.Fields.Flight.Optics.FlightRadialCore
import QG.Scalar.Measurements.Stations.Waves.StationWaveOffTime
import QG.Scalar.Measurements.Stations.Waves.StationWaveProjection

/-! The sign and shell estimates extend from the annular core by continuity. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem flight_wave_offtime {b l M δ : ℝ} (K : StationWaveColumns)
    (h : ∀ i : ModeIndex × ℤ, ∀ y : flightRadialCore,
      (0 ≤ i.2 → ‖K i y.val‖ ≤ M * ‖y‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) ∧
      ∀ H : ℝ, 1 ≤ H → |Records.dialCenteredFreq l i.2| < δ*H →
        ‖stationWaveProjection b H (K i y.val).val‖ ≤
          M * ‖y‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) :
    StationWaveOffTime b l M δ K := by
  have hDense : DenseRange flightRadialCore.subtype := by
    refine stationWaveAnnular_dense.mono ?_
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  constructor
  · intro i hi x
    refine hDense.induction_on x (isClosed_le (K i).continuous.norm
      ((continuous_norm.const_mul M).div_const _)) ?_
    intro y
    exact (h i y).1 hi
  · intro H hH i hi x
    let P : QG.Scalar.Laboratory.FaceOneBody →L[ℂ] RealFrameAmbient :=
      (stationWaveProjection b H).comp (QG.Scalar.Laboratory.faceOneBodyBand univ).subtypeL
    change ‖P (K i x)‖ ≤ M * ‖x‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13
    refine hDense.induction_on x (isClosed_le ((P.comp (K i)).continuous.norm)
      ((continuous_norm.const_mul M).div_const _)) ?_
    intro y
    exact (h i y).2 H hH hi

end QG.Scalar.Fields
