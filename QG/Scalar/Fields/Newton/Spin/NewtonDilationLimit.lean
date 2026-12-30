import QG.Scalar.Integration.Calibration.StationaryScaleDerivative
import QG.Scalar.Geometry.CalibrationNative.NativePositiveDilation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylorGradient

/-! Joint convergence in the positive dilation ratio and the strong energy field. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open private coordinates_dilatedEnergy_two_continuous from QG.Scalar.Integration.Calibration.StationaryScaleDerivative
open private dilatedEnergy_sub from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation

set_option autoImplicit false

private theorem dilated_coordinates_dist_le {t : ℝ} (ht : 0 < t) {y z : Amp}
    (hy : X 2 y) (hz : X 2 z) :
    dist (coordinates 2 (dilatedEnergy t y)) (coordinates 2 (dilatedEnergy t z)) ≤
      Real.sqrt t * (max 1 t⁻¹)^2 * xNorm 2 (y - z) := by
  rw [dist_eq_norm, ← coordinates_sub (dilatedEnergy_X_of_pos ht hy).1
    (dilatedEnergy_X_of_pos ht hz).1, ← dilatedEnergy_sub]
  have hD := dilatedEnergy_X_of_pos ht (x_sub hy hz)
  exact (coordinates_norm_le_xNorm hD.1).trans hD.2

private theorem dilated_coordinates_tendsto {s : ℕ → ℝ} {r : ℝ} (hs : ∀ n, 0 < s n) (hr : 0 < r)
    (h : Tendsto s atTop (𝓝 r)) {y : ℕ → Amp} {z : Amp} (hy : ∀ n, X 2 (y n)) (hz : X 2 z)
    (hY : Tendsto (fun n => xNorm 2 (y n - z)) atTop (𝓝 0)) :
    Tendsto (fun n => coordinates 2 (dilatedEnergy (s n) (y n))) atTop
      (𝓝 (coordinates 2 (dilatedEnergy r z))) := by
  let P (t : ℝ) := Real.sqrt t * (max 1 t⁻¹)^2
  have hP : ContinuousAt P r :=
    Real.continuous_sqrt.continuousAt.mul ((continuousAt_const.max (continuousAt_id.inv₀ hr.ne')).pow 2)
  have hPrice : Tendsto (fun n => P (s n) * xNorm 2 (y n - z)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hP.tendsto.comp h).mul hY
  have hsPos : Tendsto (fun n => (⟨s n, hs n⟩ : Ioi (0 : ℝ))) atTop
      (𝓝 (⟨r, hr⟩ : Ioi (0 : ℝ))) := tendsto_subtype_rng.mpr h
  have hFixed : Tendsto (fun n => coordinates 2 (dilatedEnergy (s n) z)) atTop
      (𝓝 (coordinates 2 (dilatedEnergy r z))) := by
    simpa only [Function.comp_def] using
      ((coordinates_dilatedEnergy_two_continuous hz).tendsto (⟨r, hr⟩ : Ioi (0 : ℝ))).comp hsPos
  have hDist (n : ℕ) : dist (coordinates 2 (dilatedEnergy (s n) z))
      (coordinates 2 (dilatedEnergy (s n) (y n))) ≤ P (s n) * xNorm 2 (y n - z) := by
    rw [dist_comm]
    exact dilated_coordinates_dist_le (hs n) (hy n) hz
  exact hFixed.congr_dist (f₂ := fun n => coordinates 2 (dilatedEnergy (s n) (y n)))
    (squeeze_zero (fun _ => dist_nonneg) hDist hPrice)

/-- Convergence in the physical order-two norm survives varying dilations
whose ratios converge to a positive limit. -/
theorem newton_dilation_limit {s : ℕ → ℝ} {r : ℝ} (hs : ∀ n, 0 < s n) (hr : 0 < r)
    (h : Tendsto s atTop (𝓝 r)) {y : ℕ → Amp} {z : Amp} (hy : ∀ n, X 2 (y n)) (hz : X 2 z)
    (hY : Tendsto (fun n => xNorm 2 (y n - z)) atTop (𝓝 0)) :
    Tendsto (fun n => trialStrongPoint (dilatedEnergy_X_of_pos (hs n) (hy n)).1) atTop
      (𝓝 (trialStrongPoint (dilatedEnergy_X_of_pos hr hz).1)) :=
  tendsto_subtype_rng.mpr (dilated_coordinates_tendsto hs hr h hy hz hY)

end QG.Scalar.Fields
