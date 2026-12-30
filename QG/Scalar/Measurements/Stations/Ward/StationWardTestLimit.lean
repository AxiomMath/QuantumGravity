import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighLabels
import QG.Scalar.Measurements.Stations.Ward.StationWardForm
import QG.Boson.AmpSpace

/-! Pass compact Cauchy test estimates to a closed cut and a smooth amplitude. -/

open Filter Set
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false

theorem stationWardTestLimit {c : Constants} {b : ℝ}
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (X : Label → StationCutList b S P)
    {z : StationCutList b S P} (hz : z ∈ closure {v | StationCauchyTest true v})
    {a : Amp} (ha : Amplitude a)
    (read : ∀ w : Label, Annular (amplitude c.hbar w) →
      (X w).form z = -2 * (pairAmp (amplitude c.hbar w) a).im)
    {g : Amp} (hg : Amplitude g) (smooth : SmoothEnergy g)
    (Q : StationCutList b S P → ℝ) (hQ : Continuous Q)
    {j : ℕ} {M L E : ℝ}
    (bound : ∀ v, StationCauchyTest true v → ∀ w : Label, Annular (amplitude c.hbar w) →
      |(X w).form v - Q v| ≤
        (M * xNorm j (energyData c w - toEnergy c g) + E) * L * ‖v‖) :
    |-2 * (pairAmp g a).im - Q z| ≤ E * L * ‖z‖ := by
  have hBound (w : Label) (hw : Annular (amplitude c.hbar w)) :
      |-2 * (pairAmp (amplitude c.hbar w) a).im - Q z| ≤
        (M * xNorm j (energyData c w - toEnergy c g) + E) * L * ‖z‖ := by
    have hForm : Continuous (fun v : StationCutList b S P => (X w).form v) :=
      (StationCutList.continuous_form b S P).comp (continuous_const.prodMk continuous_id)
    let cost := (M * xNorm j (energyData c w - toEnergy c g) + E) * L
    have hClosed : IsClosed {v : StationCutList b S P | |(X w).form v - Q v| ≤ cost * ‖v‖} :=
      isClosed_le (hForm.sub hQ).abs (continuous_const.mul continuous_norm)
    rw [← read w hw]
    exact closure_minimal (fun v hv => bound v hv w hw) hClosed hz
  obtain ⟨w, hw, hAmp, hEnergy⟩ := flight_frame_time_high_labels c hg smooth
  have hPair := pair_tendsto (fun n => (hw n).1) (fun _ => ha) hg ha
    (tendsto_subtype_rng.mp hAmp) tendsto_const_nhds
  have hIm := (Complex.continuous_im.tendsto _).comp hPair
  have hLeft : Tendsto (fun n => |-2 * (pairAmp (amplitude c.hbar (w n)) a).im - Q z|)
      atTop (𝓝 |-2 * (pairAmp g a).im - Q z|) :=
    ((hIm.const_mul (-2:ℝ)).sub tendsto_const_nhds).abs
  have hRight := ((((hEnergy j).const_mul M).add_const E).mul_const L).mul_const ‖z‖
  have h := le_of_tendsto_of_tendsto' hLeft hRight (fun n => hBound (w n) (hw n))
  simpa only [mul_zero, zero_add] using h

end QG.Scalar.Measurements.Stations
