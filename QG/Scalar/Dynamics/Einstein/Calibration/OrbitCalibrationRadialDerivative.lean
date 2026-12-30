import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRadialTest
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

/-! Differentiation of the squared screen norm restricted to a measurable frequency set. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private annulus_indicator_valid from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private openingIndicator openingIndicator_ampLp from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalMotion

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem orbit_radial_derivative {y : ℝ → Amp} (hy : ∀ t, Amplitude (y t)) {s : ℝ}
    (F : ↥screenSpace →L[ℝ] ℝ) (hF : Amplitude (orbitVelocity F))
    {A : Set Space3} (hA : MeasurableSet A) (hv : Amplitude (orbitRadialTest A (y s)))
    (hd : HasDerivAt (fun t => orbitPoint (hy t)) (orbitPoint hF) s) :
    HasDerivAt (fun t => normAmp (A.indicator (y t)) ^ 2) (F (orbitPoint hv)) s := by
  let : InnerProductSpace ℝ RealFrameAmbient := InnerProductSpace.complexToReal
  let p (t : ℝ) := ampLp (A.indicator (y t))
  have hAmbient : HasDerivAt (fun t => ampLp (y t)) (ampLp (orbitVelocity F)) s :=
    screenSpace.subtypeL.hasFDerivAt.comp_hasDerivAt s hd
  have hCut : HasDerivAt p (ampLp (A.indicator (orbitVelocity F))) s := by
    have h := ((openingIndicator hA).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hAmbient
    change HasDerivAt (fun t => openingIndicator hA (ampLp (y t)))
      (openingIndicator hA (ampLp (orbitVelocity F))) s at h
    simpa only [p, openingIndicator_ampLp hA hF, fun t => openingIndicator_ampLp hA (hy t)] using h
  have hPair : pairAmp (A.indicator (y s)) (A.indicator (orbitVelocity F)) =
      pairAmp (A.indicator (y s)) (orbitVelocity F) := by
    apply integral_congr_ae
    exact ae_of_all _ fun k => by by_cases hk : k ∈ A <;> simp [hk]
  have hSlope : 2 * (pairAmp (A.indicator (y s)) (A.indicator (orbitVelocity F))).re =
      F (orbitPoint hv) := by
    rw [hPair, ← pair_conj (orbitVelocity F) (A.indicator (y s)), Complex.conj_re]
    exact orbit_radial_test_pair F hv
  have hSquare : HasDerivAt (fun t => ‖p t‖ ^ 2)
      (2 * (⟪p s, ampLp (A.indicator (orbitVelocity F))⟫_ℂ).re) s := hCut.norm_sq
  have hY (t : ℝ) := annulus_indicator_valid hA (hy t)
  simpa only [p, fun t => ampLp_norm (hY t),
    ampLp_inner (hY s) (annulus_indicator_valid hA hF), hSlope] using hSquare

end QG.Scalar.Dynamics.Einstein
