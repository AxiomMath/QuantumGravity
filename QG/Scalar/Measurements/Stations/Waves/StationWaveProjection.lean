import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! The momentum-shell projection on the original one-particle amplitude. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson
open private openingIndicator openingIndicatorValue openingIndicatorValue_ae openingIndicator_ampLp
  from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability

set_option autoImplicit false

private theorem stationWaveProjection_measurable (b H : ℝ) :
    MeasurableSet {p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H} := by
  have hWeight : Measurable (fun p : Space3 => 1+b*‖p‖) :=
    measurable_const.add (measurable_const.mul measurable_norm)
  exact (measurableSet_le measurable_const hWeight).inter
    (measurableSet_lt hWeight measurable_const)

/-- Restrict to the half-open physical shell for the frozen momentum weight. -/
noncomputable def stationWaveProjection (b H : ℝ) : RealFrameAmbient →L[ℂ] RealFrameAmbient :=
  openingIndicator (stationWaveProjection_measurable b H)

theorem stationWaveProjection_contract (b H : ℝ) (v : RealFrameAmbient) :
    ‖stationWaveProjection b H v‖ ≤ ‖v‖ := by
  let S : Set Space3 := {p | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}
  change ‖openingIndicatorValue (stationWaveProjection_measurable b H) v‖ ≤ ‖v‖
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [openingIndicatorValue_ae (stationWaveProjection_measurable b H) v] with p hp
  rw [hp]
  by_cases h : p ∈ S
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

theorem stationWaveProjection_norm (b H : ℝ) {f : Amp} (hf : Amplitude f) :
    ‖stationWaveProjection b H (ampLp f)‖ =
      normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator f) := by
  rw [stationWaveProjection, openingIndicator_ampLp _ hf,
    ampLp_norm (annulus_indicator_valid (stationWaveProjection_measurable b H) hf)]

end QG.Scalar.Measurements.Stations
