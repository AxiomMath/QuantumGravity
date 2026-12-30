import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Geometry.Flow.WordNorm
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement

/-! Differentiation in the frame rotating by the free flight. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields QG.Scalar.Laboratory
open QG.Scalar.Geometry (coordinates_smul x_smul)
open QG.Scalar.Geometry.Dirichlet
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem flight_sub (t : ℝ) (u v : Amp) :
    freeFlight t (u - v) = freeFlight t u - freeFlight t v := by
  funext k i
  simp only [freeFlight, Pi.sub_apply, mul_sub]

private theorem flight_real_smul (t a : ℝ) (u : Amp) :
    freeFlight t (a • u) = a • freeFlight t u := by
  funext k i
  simp only [freeFlight, Pi.smul_apply, Complex.real_smul]
  ring

private theorem speed_X_zero {y : Amp} (hy : X 1 y) : X 0 (vectorField y) :=
  (vectorField_bound_of_spatial 0 (fun j => (spatialAxis_bound 0 j hy).1)).1

private theorem flight_amp_deriv {y : Amp} (hy : SmoothEnergy y) (t : ℝ) :
    HasDerivAt (fun s => ampLp (freeFlight s y))
      (ampLp (vectorField (freeFlight t y))) t := by
  let u (r : ℝ) := r⁻¹ • (freeFlight (t + r) y - freeFlight t y)
  have hX (s : ℝ) : X 0 (freeFlight s y) := freeFlight_X s (hy 0)
  have hu (r : ℝ) : X 0 (u r) := x_smul _ (x_sub (hX _) (hX _))
  have hSpeed : X 0 (vectorField (freeFlight t y)) :=
    speed_X_zero (freeFlight_X t (hy 1))
  have hCoords := hasDerivAt_iff_tendsto_slope_zero.mp (newton_free_flight_hasDerivAt hy 0 t)
  have hLimit : Tendsto (fun r => ampLp (u r)) (𝓝[≠] (0 : ℝ))
      (𝓝 (ampLp (vectorField (freeFlight t y)))) := by
    apply ampLp_tendsto_of_coordinates hSpeed hu
    apply hCoords.congr
    intro r
    dsimp only [u]
    rw [coordinates_smul _ (x_sub (hX _) (hX _)), coordinates_sub (hX _) (hX _)]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply hLimit.congr
  intro r
  have hLeft := freeFlight_valid (t + r) (amplitude_norm_of_order (hy 0)).1
  have hRight := freeFlight_valid t (amplitude_norm_of_order (hy 0)).1
  dsimp only [u]
  rw [ampLp_real_smul (amplitude_sub hLeft hRight), ampLp_sub hLeft hRight]

theorem broad_arc_rotate {T q : ℝ} {f : ℝ → Amp} {v : Amp}
    (hf : ∀ s, Amplitude (f s)) (hq : SmoothEnergy (f q)) (hv : SmoothEnergy v)
    (hd : HasDerivAt (fun s => ampLp (f s)) (ampLp (vectorField (f q) + v)) q) :
    HasDerivAt (fun s => ampLp (freeFlight (T-s) (f s)))
      (ampLp (freeFlight (T-q) v)) q := by
  let u (s : ℝ) := freeFlight (s-q) (f q)
  let e (s : ℝ) := f s - u s
  let z (r : ℝ) := r⁻¹ • e (q+r)
  let R (r : ℝ) := T - (q+r)
  have hu (s : ℝ) : Amplitude (u s) := freeFlight_valid _ (hf q)
  have he (s : ℝ) : Amplitude (e s) := amplitude_sub (hf s) (hu s)
  have hz (r : ℝ) : Amplitude (z r) := line_valid (he (q+r)) r⁻¹
  have hvAmp := (amplitude_norm_of_order (hv 0)).1
  have hSpeed := (amplitude_norm_of_order (speed_X_zero (hq 1))).1
  have heZero : e q = 0 := by simp only [e, u, sub_self, freeFlight_zero]
  have huDeriv : HasDerivAt (fun s => ampLp (u s)) (ampLp (vectorField (f q))) q := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [u, add_sub_cancel_left, sub_self]
    simpa only [zero_add, freeFlight_zero] using (flight_amp_deriv hq 0).tendsto_slope_zero
  have heDeriv : HasDerivAt (fun s => ampLp (e s)) (ampLp v) q := by
    have hDiff := hd.fun_sub huDeriv
    rw [ampLp_add hSpeed hvAmp, add_sub_cancel_left] at hDiff
    simpa only [e, ampLp_sub (hf _) (hu _)] using hDiff
  have hzLimit : Tendsto (fun r => ampLp (z r)) (𝓝[≠] (0 : ℝ)) (𝓝 (ampLp v)) := by
    apply (hasDerivAt_iff_tendsto_slope_zero.mp heDeriv).congr
    intro r
    simp only [z, ampLp_real_smul (he (q+r)), heZero, ampLp_zero, sub_zero]
  have hTime : Tendsto R (𝓝[≠] (0 : ℝ)) (𝓝 (T-q)) := by
    have hContinuous : Continuous R := by dsimp only [R]; fun_prop
    simpa only [R, add_zero] using (hContinuous.tendsto 0).mono_left nhdsWithin_le_nhds
  have hMoving := (flight_amp_deriv hv (T-q)).continuousAt.tendsto.comp hTime
  have hError : Tendsto (fun r => ampLp (freeFlight (R r) (z r - v)))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hNorm (r : ℝ) : ‖ampLp (freeFlight (R r) (z r - v))‖ = normAmp (z r - v) := by
      rw [ampLp_norm (freeFlight_valid _ (amplitude_sub (hz r) hvAmp)),
        ← xNorm_zero_eq_normAmp, newton_free_flight_xNorm, xNorm_zero_eq_normAmp]
    simpa only [hNorm] using (ampLp_tendsto hz hvAmp).mp hzLimit
  have hRotate : Tendsto (fun r => ampLp (freeFlight (R r) (z r)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (ampLp (freeFlight (T-q) v))) := by
    have hSum := hError.add hMoving
    rw [zero_add] at hSum
    apply hSum.congr
    intro r
    change ampLp (freeFlight (R r) (z r - v)) + ampLp (freeFlight (R r) v) = _
    rw [flight_sub, ampLp_sub (freeFlight_valid _ (hz r)) (freeFlight_valid _ hvAmp), sub_add_cancel]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply hRotate.congr
  intro r
  have hTimeAdd : (q+r-q) + R r = T-q := by dsimp only [R]; ring
  dsimp only [z, e, u]
  rw [flight_real_smul, flight_sub, ← freeFlight_add_time, hTimeAdd,
    ampLp_real_smul (amplitude_sub (freeFlight_valid _ (hf _)) (freeFlight_valid _ (hf _))),
    ampLp_sub (freeFlight_valid _ (hf _)) (freeFlight_valid _ (hf _))]

end QG.Scalar.Dynamics.Radiation
