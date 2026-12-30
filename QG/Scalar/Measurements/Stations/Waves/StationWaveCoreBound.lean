import QG.Scalar.Measurements.Stations.Waves.StationWaveShellApprox
import QG.Scalar.Fields.Flight.Optics.FlightWavePolar

/-! Continuous wave probe bounds extend from annular tests to the physical screen. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open ScalarModel Boson Fields Set
open scoped InnerProductSpace

set_option autoImplicit false

private theorem stationWaveBound_of_approx {c : Constants} {T : Tangent} {r : Label → ℂ}
    {U V : QG.Scalar.Laboratory.FaceOneBody} (h : FlightWavePair c T r U V) {M : ℝ}
    {P : Amp → Prop} {v : QG.Scalar.Laboratory.FaceOneBody}
    (core : ∀ z : Amp, ∀ hz : Annular z, P z →
      |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * normAmp z))
    (approx : ∀ ε > (0:ℝ), ∃ z : Amp, ∃ hz : Annular z,
      ‖QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1 - v‖ ≤ ε ∧ P z) :
    |flightWaveProbe c T r v| ≤ 2 * (M * ‖v‖) := by
  let C : Set QG.Scalar.Laboratory.FaceOneBody := {w | |flightWaveProbe c T r w| ≤ 2 * (M * ‖w‖)}
  have hInner : Continuous (fun w : QG.Scalar.Laboratory.FaceOneBody => ⟪w,U + Complex.I • V⟫_ℂ) :=
    (continuous_id : Continuous (fun w : QG.Scalar.Laboratory.FaceOneBody => w)).inner (𝕜 := ℂ)
      (continuous_const : Continuous (fun _ : QG.Scalar.Laboratory.FaceOneBody => U + Complex.I • V))
  have hProbe : Continuous (flightWaveProbe c T r) := by
    rw [funext h.probe]
    exact (Complex.continuous_im.comp hInner).const_mul (2 : ℝ)
  have hClosed : IsClosed C :=
    isClosed_le hProbe.abs (continuous_const.mul (continuous_const.mul continuous_norm))
  change v ∈ C
  rw [← hClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz, hNear, hP⟩ := approx (ε/2) (half_pos hε)
  refine ⟨QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1, ?_, ?_⟩
  · change |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * ‖ampLp z‖)
    rw [ampLp_norm hz.1]
    exact core z hz hP
  · rw [dist_comm, dist_eq_norm]
    exact hNear.trans_lt (half_lt_self hε)

theorem stationWaveCoreSign {c : Constants} {T : Tangent} {r : Label → ℂ} {U V : QG.Scalar.Laboratory.FaceOneBody}
    (h : FlightWavePair c T r U V) {M : ℝ}
    (core : ∀ z : Amp, ∀ hz : Annular z,
      |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * normAmp z)) :
    ∀ v, |flightWaveProbe c T r v| ≤ 2 * (M * ‖v‖) := by
  intro v
  refine stationWaveBound_of_approx (P := fun _ => True) h (fun z hz _ => core z hz) ?_
  intro ε hε
  obtain ⟨z, hz, hNear⟩ := stationWaveAnnular_approx v ε hε
  exact ⟨z, hz, hNear, trivial⟩

theorem stationWaveCoreShell {c : Constants} {T : Tangent} {r : Label → ℂ} {U V : QG.Scalar.Laboratory.FaceOneBody}
    (h : FlightWavePair c T r U V) {b H M : ℝ} (hb : 0 < b) (hH : 1 ≤ H)
    (core : ∀ z : Amp, ∀ hz : Annular z, (∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H) →
      |flightWaveProbe c T r (QG.Scalar.Laboratory.faceOneBodyOfAmp z hz.1)| ≤ 2 * (M * normAmp z)) :
    ∀ v : QG.Scalar.Laboratory.FaceOneBody, stationWaveProjection b H v.val = v.val →
      |flightWaveProbe c T r v| ≤ 2 * (M * ‖v‖) := by
  intro v hv
  exact stationWaveBound_of_approx h core (stationWaveShell_approx hb hH v hv)

end QG.Scalar.Measurements.Stations
