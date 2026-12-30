import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy
import QG.Scalar.Geometry.Flow.AmplitudeCurve
import QG.Scalar.Geometry.Dirichlet.PhaseRiesz
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Returns.Sharp.SharpClosingContinuity
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Laboratory.Communication.Offers.StageSmooth

/-! Differentiation of a moving laboratory label in the freely rotating frame. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint)
open private point_repr from QG.Scalar.Geometry.Normalization.EpochProjection
open private coordinates_zero_ae xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private frameCoordinates frameCoordinates_ae from QG.Scalar.Geometry.Dirichlet.PhaseRiesz
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private broadFlightEquiv broadFlightMap_point
  from QG.Scalar.Dynamics.Radiation.Counting.LargeBroadWaitTangent
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private bracket_pow_le_labelWeight from QG.Scalar.Laboratory.Communication.Offers.StageSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem flight_frame_coordinates {f : Amp} (hf : Amplitude f) :
    frameCoordinates (coordinates 0 f) = ampLp f := by
  have hx : X 0 f := by simpa only [X, xWeight_zero_eq] using hf
  apply frameRep_ext
  filter_upwards [frameCoordinates_ae (coordinates 0 f),
    ae_all_iff.mpr (fun i => coordinates_zero_ae hx i), frameRep_ampLp hf]
    with k hm hc ha
  rw [hm, ha]
  exact funext hc

private theorem flight_fixed_derivative {f : Amp} (hf : SmoothEnergy f) (t : ℝ) :
    HasDerivAt (fun u => ampLp (freeFlight u f))
      (ampLp (vectorField (freeFlight t f))) t := by
  have hA : Amplitude f := (amplitude_norm_of_order (hf 0)).1
  have hV : Amplitude (vectorField (freeFlight t f)) :=
    (amplitude_norm_of_order (QG.Scalar.Laboratory.newton_vector_smooth (fun m => freeFlight_X t (hf m)) 0)).1
  have h := (frameCoordinates.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (QG.Scalar.Laboratory.newton_free_flight_hasDerivAt hf 0 t)
  change HasDerivAt (fun u => frameCoordinates (coordinates 0 (freeFlight u f)))
    (frameCoordinates (coordinates 0 (vectorField (freeFlight t f)))) t at h
  simpa only [flight_frame_coordinates hV,
    fun u => flight_frame_coordinates (freeFlight_valid u hA)] using h

private def flightHilbert : Hilbert where
  E := amplitudeSpace

private theorem flight_point (t : ℝ) {f : Amp} (hf : Amplitude f) :
    broadFlightEquiv t (amplitudePoint hf) = amplitudePoint (freeFlight_valid t hf) :=
  broadFlightMap_point t hf

private theorem flight_continuous (z : amplitudeSpace) :
    Continuous (fun t => broadFlightEquiv t z) := by
  obtain ⟨f, hf, rfl⟩ := point_repr z
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.2
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := annular_approx_amp hf (show 0 < ε / 3 by positivity)
  let w := amplitudePoint hg.1
  have hdist : dist (amplitudePoint hf) w < ε / 3 := by
    change dist (ampLp f) (ampLp g) < ε / 3
    rw [dist_eq_norm, ← ampLp_sub hf hg.1, ampLp_norm (amplitude_sub hf hg.1)]
    exact hfg
  have hNear : ContinuousAt (fun u => broadFlightEquiv u w) t := by
    apply tendsto_subtype_rng.mpr
    simp only [w, flight_point]
    change Tendsto (fun u => ampLp (freeFlight u g)) (𝓝 t) (𝓝 (ampLp (freeFlight t g)))
    exact (annular_freeFlight_continuous hg).continuousAt.tendsto
  obtain ⟨δ, hδ, hLocal⟩ := Metric.continuousAt_iff.mp hNear (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  calc
    dist (broadFlightEquiv u (amplitudePoint hf)) (broadFlightEquiv t (amplitudePoint hf)) ≤
        dist (amplitudePoint hf) w + dist (broadFlightEquiv u w) (broadFlightEquiv t w) +
          dist w (amplitudePoint hf) := by
      simpa only [(broadFlightEquiv u).isometry.dist_eq, (broadFlightEquiv t).isometry.dist_eq] using
        dist_triangle4 (broadFlightEquiv u (amplitudePoint hf)) (broadFlightEquiv u w)
          (broadFlightEquiv t w) (broadFlightEquiv t (amplitudePoint hf))
    _ < ε := by
      rw [dist_comm w]
      linarith [hLocal hu]

private theorem flight_point_derivative {s : ℝ} {f : ℝ → Amp} {g : Amp}
    (hf : ∀ u, Amplitude (f u)) (hg : Amplitude g)
    (hd : HasDerivAt (fun u => ampLp (f u)) (ampLp g) s) :
    HasDerivAt (fun u => amplitudePoint (hf u)) (amplitudePoint hg) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  exact tendsto_subtype_rng.mpr hd

private theorem flight_moving_of_smooth {s a : ℝ} {p : ℝ → ℝ} {f : ℝ → Amp} {g : Amp}
    (hp : HasDerivAt p a s) (hf : ∀ u, Amplitude (f u)) (hw : SmoothEnergy (f s))
    (hg : Amplitude g) (hd : HasDerivAt (fun u => ampLp (f u)) (ampLp g) s) :
    HasDerivAt (fun u => ampLp (freeFlight (p u) (f u)))
      (ampLp (a • vectorField (freeFlight (p s) (f s)) + freeFlight (p s) g)) s := by
  let q := vectorField (freeFlight (p s) (f s))
  have hq : Amplitude q :=
    (amplitude_norm_of_order (QG.Scalar.Laboratory.newton_vector_smooth (fun m => freeFlight_X (p s) (hw m)) 0)).1
  have hqA : Amplitude (a • q) := line_valid hq a
  have hU (z : flightHilbert.E) : ContinuousAt (fun u => broadFlightEquiv (p u) z) s :=
    (flight_continuous z).continuousAt.comp hp.continuousAt
  have hClock : HasDerivAt (fun u => broadFlightEquiv (p u) (amplitudePoint (hf s)))
      (amplitudePoint hqA) s := by
    simp only [flight_point]
    apply flight_point_derivative (fun u => freeFlight_valid (p u) (hf s)) hqA
    simpa only [Function.comp_def, ampLp_real_smul hq a] using
      (flight_fixed_derivative hw (p s)).scomp s hp
  have h := response_moving_clock_deriv (H := flightHilbert)
    (fun u => broadFlightEquiv (p u)) hU (flight_point_derivative hf hg hd) hClock
  have hAmbient := (amplitudeSpace.subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s h
  have hgFlight := freeFlight_valid (p s) hg
  change HasDerivAt (fun u => (broadFlightEquiv (p u) (amplitudePoint (hf u)) : RealFrameAmbient))
    ((amplitudePoint hqA + broadFlightEquiv (p s) (amplitudePoint hg) : amplitudeSpace) :
      RealFrameAmbient) s at hAmbient
  simp only [flight_point, Submodule.coe_add] at hAmbient
  change HasDerivAt (fun u => ampLp (freeFlight (p u) (f u)))
    (ampLp (a • q) + ampLp (freeFlight (p s) g)) s at hAmbient
  change HasDerivAt (fun u => ampLp (freeFlight (p u) (f u)))
    (ampLp (a • q + freeFlight (p s) g)) s
  rw [ampLp_add hqA hgFlight]
  exact hAmbient

private theorem flight_smooth {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) : SmoothEnergy f := by
  intro m
  have hm : Measurable (fun k : Space3 => bracket k ^ m) := by
    unfold bracket
    fun_prop
  have hb := (weightAmp_budget hf hm (hw m) zero_le_one fun k => by
    have hBracket : 0 ≤ bracket k := Real.sqrt_nonneg _
    rw [one_mul, abs_of_nonneg (pow_nonneg hBracket m),
      abs_of_nonneg (labelWeight_nonneg m k)]
    exact bracket_pow_le_labelWeight m k).1
  have he : xWeight m f = weightAmp (fun k => bracket k ^ m) f := by
    funext k i
    simp only [xWeight, weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [X, he]
  exact hb

private theorem flight_weight_smooth {f : Amp} (hf : Amplitude f)
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    SmoothEnergy (weightAmp (labelWeight 1) f) := by
  intro m
  let w (k : Space3) := bracket k ^ m * labelWeight 1 k
  have hm : Measurable (fun k : Space3 => bracket k ^ m) := by
    unfold bracket
    fun_prop
  have hb := (weightAmp_budget hf (hm.mul (LabelBounds.measurable_labelWeight 1))
    (hw (m + 1)) zero_le_one fun k => by
      change |bracket k ^ m * labelWeight 1 k| ≤ 1 * |labelWeight (m + 1) k|
      have hBracket : bracket k ≤ 1 + ‖k‖ := by
        unfold bracket
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg k]⟩
      have hBracket₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
      rw [one_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hBracket₀ m)
        (labelWeight_nonneg 1 k)), abs_of_nonneg (labelWeight_nonneg (m + 1) k)]
      calc
        bracket k ^ m * labelWeight 1 k ≤ (1 + ‖k‖) ^ m * labelWeight 1 k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBracket₀ hBracket m)
            (labelWeight_nonneg 1 k)
        _ = labelWeight (m + 1) k := by simp only [labelWeight, pow_succ]; ring).1
  have he : xWeight m (weightAmp (labelWeight 1) f) = weightAmp w f := by
    funext k i
    simp only [xWeight, weightedAmp, weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
      w, Complex.ofReal_mul]
    ring
  rw [X, he]
  exact hb

/-- Differentiate both the scalar free-flight clock and the moving amplitude
in the physical Lebesgue L² space. -/
theorem high_flight_derivative {s a : ℝ} {p : ℝ → ℝ} {f : ℝ → Amp} {g : Amp}
    (hp : HasDerivAt p a s) (hf : ∀ u, Amplitude (f u))
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (f s))) (hg : Amplitude g)
    (hd : HasDerivAt (fun u => ampLp (f u)) (ampLp g) s) :
    HasDerivAt (fun u => ampLp (freeFlight (p u) (f u)))
      (ampLp (a • vectorField (freeFlight (p s) (f s)) + freeFlight (p s) g)) s :=
  flight_moving_of_smooth hp hf (flight_smooth (hf s) hw) hg hd

/-- The same product rule holds after applying the order-one label weight. -/
theorem high_flight_weighted_derivative {s a : ℝ} {p : ℝ → ℝ} {f : ℝ → Amp} {g : Amp}
    (hp : HasDerivAt p a s) (hf : ∀ u, Amplitude (f u))
    (hw : ∀ m, Amplitude (weightAmp (labelWeight m) (f s)))
    (hfW : ∀ u, Amplitude (weightAmp (labelWeight 1) (f u)))
    (hgW : Amplitude (weightAmp (labelWeight 1) g))
    (hd : HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1) (f u)))
      (ampLp (weightAmp (labelWeight 1) g)) s) :
    HasDerivAt (fun u => ampLp (weightAmp (labelWeight 1) (freeFlight (p u) (f u))))
      (ampLp (weightAmp (labelWeight 1)
        (a • vectorField (freeFlight (p s) (f s)) + freeFlight (p s) g))) s := by
  have h := flight_moving_of_smooth hp hfW (flight_weight_smooth (hf s) hw) hgW hd
  have he : a • vectorField (freeFlight (p s) (weightAmp (labelWeight 1) (f s))) +
      freeFlight (p s) (weightAmp (labelWeight 1) g) =
      weightAmp (labelWeight 1)
        (a • vectorField (freeFlight (p s) (f s)) + freeFlight (p s) g) := by
    funext k i
    simp only [weightAmp, vectorField, freeFlight, Pi.smul_apply, Pi.add_apply, Complex.real_smul,
      smul_eq_mul]
    ring
  simpa only [softBall_weight_flight, he] using h

end QG.Scalar.Fields
