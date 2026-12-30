import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHarmonic
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentValue
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentScale

/-! Combine decay of the undifferentiated time average with a polynomial bound on its angular jets. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open Fields
open Barriers (modes)
open private time_complex_jets from QG.Scalar.Fields.Flight.Time.FlightFrameTimeHarmonic
open private timeCurl_continuous from QG.Scalar.Fields.Flight.Time.FlightFrameTimeFubini

set_option autoImplicit false
set_option maxHeartbeats 1800000

def stationWaveMomentScore (c : Constants) (m : ModeIndex) (v : Axis → Space3 → ℂ) : ℂ :=
  (flightFrameTimeWeight c m : ℂ) *
    ∫ a : Angle, ∑ i : Axis, v i a.val * (oddCurl (modes.atMode m) a.val i : ℂ) ∂solid

/-- Only the values must decay. Through order fifteen it suffices
to allow linear growth with carrier plus temporal frequency. -/
def StationWaveMomentJets (v : Axis → Space3 → ℂ) (R M : ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (v i)) ∧
  (∀ i, ∀ a : Angle, ‖v i a.val‖ ≤ M/R^15) ∧
  ∀ i, ∀ k ≤ 15, ∀ a : Angle, ‖iteratedFDeriv ℝ k (v i) a.val‖ ≤ M*R

theorem stationWaveMomentScore_bound (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ {v : Axis → Space3 → ℂ} {R M : ℝ}, 1 ≤ R → 0 ≤ M →
    StationWaveMomentJets v R M → ∀ m : ModeIndex, m.type = .odd →
      ‖stationWaveMomentScore c m v‖ ≤ K / (R+(m.degree:ℝ))^15 * M := by
  obtain ⟨C,hC,low⟩ := stationWaveMomentValue
  obtain ⟨D,hD,high⟩ := time_complex_jets
  obtain ⟨K,hK,price⟩ := stationWaveMomentScale c hC hD
  refine ⟨K,hK,?_⟩
  rintro v R M hR hM ⟨smooth,value,jets⟩ m hm
  have hp := zero_le_one.trans hR
  rw [stationWaveMomentScore,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact price hR hM (norm_nonneg _) m hm
    (low (by positivity) value m hm) (high smooth (mul_nonneg hM hp) jets m)

/-- Approximation in values alone controls each fixed odd coefficient. -/
theorem stationWaveMomentScore_error (c : Constants) (m : ModeIndex) (hm : m.type = .odd) :
    ∃ C ≥ (0:ℝ), ∀ {v w : Axis → Space3 → ℂ}, (∀ i, Continuous (v i)) →
      (∀ i, Continuous (w i)) → ∀ {η : ℝ}, 0 ≤ η →
      (∀ i, ∀ a : Angle, ‖v i a.val - w i a.val‖ ≤ η) →
      ‖stationWaveMomentScore c m v - stationWaveMomentScore c m w‖ ≤ C*η := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  obtain ⟨C,hC,low⟩ := stationWaveMomentValue
  have ha : 0 ≤ angular m := by unfold angular; positivity
  refine ⟨‖(flightFrameTimeWeight c m : ℂ)‖ * (C * angular m),by positivity,?_⟩
  let f (v : Axis → Space3 → ℂ) (a : Angle) :=
    ∑ i : Axis, v i a.val * (oddCurl (modes.atMode m) a.val i : ℂ)
  have hi {v : Axis → Space3 → ℂ} (hv : ∀ i, Continuous (v i)) : Integrable (f v) solid := by
    have hc : Continuous (f v) := continuous_finsetSum _ fun i _ =>
      ((hv i).comp continuous_subtype_val).mul
        (Complex.continuous_ofReal.comp (timeCurl_continuous m i))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  intro v w hv hw η hη err
  have hSub : stationWaveMomentScore c m v - stationWaveMomentScore c m w =
      stationWaveMomentScore c m (v-w) := by
    let G : ℂ := flightFrameTimeWeight c m
    change G * (∫ a, f v a ∂solid) - G * (∫ a, f w a ∂solid) =
      G * ∫ a, f (v-w) a ∂solid
    rw [← mul_sub,← integral_sub (hi hv) (hi hw)]
    simp only [f,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [hSub,stationWaveMomentScore,norm_mul]
  refine (mul_le_mul_of_nonneg_left (low (v := v-w) hη err m hm) (norm_nonneg _)).trans_eq ?_
  rw [← mul_assoc]

end QG.Scalar.Measurements.Stations
