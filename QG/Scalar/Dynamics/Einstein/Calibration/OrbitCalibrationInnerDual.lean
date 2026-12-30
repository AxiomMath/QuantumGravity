import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalAdjoint

/-! Uniform convergence in the open slot of a fixed inner pair. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private inner_taper_norm_le orbit_inner_pair_eq_inner orbit_inner_pair_limit_eq_inner
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerLimit
open private calibration_annular_wave_bound orbit_calibration_cut_valid
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

/-- For a fixed annulus, position and physical first input, the real
localized inner pair tends to the tapered pairing, uniformly on the
unit ball of the second amplitude. -/
theorem orbit_calibration_inner_dual_uniform {j : ℕ} (t : Index j) (p : Space3)
    {z : Amp} (hz : Amplitude z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ v : Amp, Amplitude v →
      |orbitInnerPair t ℓ z v p -
        (pairAmp (weightAmp (pairTaper t) z) (weightAmp (pairTaper t) v)).re| ≤
          ε * normAmp v := by
  let s := radius t
  let T := orbitCalibrationInnerTaper t
  let P := orbitCalibrationAnnularCut s
  let K (ℓ : ℝ) := orbitCalibrationLocalizer s ℓ p
  let y := T (P (orbitPoint hz))
  let f : screenSpace →L[ℝ] ℝ := (innerSL ℝ y).comp T
  have hHalf : 0 < ε / 2 := half_pos hε
  have hStrong := Metric.tendsto_nhds.mp
    (orbit_calibration_inner_taper_tendsto t p (orbitPoint hz)) (ε / 2) hHalf
  have hDual := orbit_calibration_local_dual_uniform (radius_pos t) p f hHalf
  filter_upwards [hStrong, hDual, eventually_gt_atTop (0 : ℝ)] with ℓ hClose hTest hℓ
  intro v hv
  let x := orbitPoint hv
  have hClose' : ‖T (K ℓ (orbitPoint hz)) - y‖ < ε / 2 := by
    simpa only [dist_eq_norm] using hClose
  have hx : ‖T (K ℓ x)‖ ≤ normAmp v := calc
    _ ≤ ‖K ℓ x‖ := inner_taper_norm_le t _
    _ ≤ ‖x‖ := (K ℓ).le_opNorm x |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) (orbit_calibration_localizer_norm s ℓ p))
    _ = _ := orbit_point_norm hv
  have hTest' : |⟪y,T (K ℓ x)⟫_ℝ - ⟪y,T (P x)⟫_ℝ| ≤ (ε / 2) * normAmp v := by
    have hWave := (calibration_annular_wave_bound s hℓ p hv).1
    have hCut := orbit_calibration_cut_valid s hv
    change |f (K ℓ x) - f (P x)| ≤ _
    rw [orbit_calibration_localizer_apply s hℓ p hv hWave, orbit_calibration_cut_apply s hv hCut]
    exact hTest v hv hWave hCut
  have hFirst : |⟪T (K ℓ (orbitPoint hz)) - y,T (K ℓ x)⟫_ℝ| ≤ (ε / 2) * normAmp v :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hClose'.le hx (norm_nonneg _) hHalf.le)
  have hSplit : ⟪T (K ℓ (orbitPoint hz)),T (K ℓ x)⟫_ℝ - ⟪y,T (P x)⟫_ℝ =
      ⟪T (K ℓ (orbitPoint hz)) - y,T (K ℓ x)⟫_ℝ +
        (⟪y,T (K ℓ x)⟫_ℝ - ⟪y,T (P x)⟫_ℝ) := by
    rw [inner_sub_left]
    ring
  rw [orbit_inner_pair_eq_inner t hℓ p hz hv, orbit_inner_pair_limit_eq_inner t hz hv]
  change |⟪T (K ℓ (orbitPoint hz)),T (K ℓ x)⟫_ℝ - ⟪y,T (P x)⟫_ℝ| ≤ _
  rw [hSplit]
  exact (abs_add_le _ _).trans ((add_le_add hFirst hTest').trans_eq (by ring))

end QG.Scalar.Dynamics.Einstein
