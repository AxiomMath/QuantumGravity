import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskSubsequence
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskStrong
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMaskSum
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCorrection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationChord

/-! Subsequential convergence of the fixed-colour corrections in the screen space. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical.BH.RegularFlow
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)

set_option autoImplicit false

/-- The screen-space point of the masked physical correction. -/
def orbitCorrectionPoint (c : Constants) (M : OrbitMask) (x : Amp) : ↥screenSpace :=
  orbitPoint (amplitude_norm_of_order (orbit_correction_X c M x)).1

/-- A fixed input's bank corrections have a strongly convergent subsequence for each colour. -/
theorem orbit_correction_subsequence (c : Constants) (W : Windows) (first i : ℕ) (v : Amp)
    {L : ℕ → ℝ} (hl : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ↥screenSpace,
      Tendsto (fun n => orbitCorrectionPoint c (OrbitMask.bank W first i (hl (φ n))) v)
        atTop (𝓝 x) := by
  obtain ⟨φ, hφ, value, hMeas, hBounds, hValue⟩ := orbit_bank_mask_subsequence W first i hl hL
  let M (n : ℕ) := OrbitMask.bank W first i (hl (φ n))
  let N : OrbitMask := ⟨value, hMeas, hBounds⟩
  let u := trialStrongWhiteInput (coordinates 2 v)
  have hRiesz : Tendsto (fun n => orbitMaskRiesz c (M n) u u) atTop
      (𝓝 (orbitMaskRiesz c N u u)) :=
    orbit_mask_riesz_strong c u u hValue
  refine ⟨φ, hφ, orbitCorrectionPoint c N v, ?_⟩
  change Tendsto (fun n => orbitCorrectionPoint c (M n) v) atTop
    (𝓝 (orbitCorrectionPoint c N v))
  rw [Metric.tendsto_nhds] at hRiesz ⊢
  intro ε hε
  filter_upwards [hRiesz ε hε] with n hn
  rw [dist_eq_norm] at hn ⊢
  have hDiff := (trialShearCoordinates_sub (orbit_correction_X c (M n) v)
    (orbit_correction_X c N v)).1
  calc
    _ = normAmp (orbitCorrection c (M n) v - orbitCorrection c N v) := by
      simp only [orbitCorrectionPoint, ← orbit_point_sub, orbit_point_norm]
    _ ≤ xNorm 2 (orbitCorrection c (M n) v - orbitCorrection c N v) :=
      (amplitude_norm_of_order hDiff).2
    _ = ‖orbitMaskRiesz c (M n) u u - orbitMaskRiesz c N u u‖ :=
      orbit_configuration_sub_norm _ _
    _ < ε := hn

end QG.Scalar.Dynamics.Einstein
