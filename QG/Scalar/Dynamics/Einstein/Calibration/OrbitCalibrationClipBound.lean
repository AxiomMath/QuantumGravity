import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlateau
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

/-! Boundedness at a fixed stage and local cancellation on the cutoff plateau. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Fields
open private normalizer_bound from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- The squared normalizer is uniformly bounded on screen inputs at each stage. -/
theorem orbit_clip_bound (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : E, |orbitClip j x| ≤ C := by
  refine ⟨((j : ℝ)^128)^2, sq_nonneg _, fun x => ?_⟩
  rw [orbitClip, orbit_calibration_factors_eq, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (normalizer_bound j _ _) 2

/-- The squared band reading cancels the clip in a neighborhood of each
sufficiently late input, so the product has value one and derivative zero. -/
theorem orbit_clip_eventually_cancelled {j : ℕ → ℕ} {X : ℕ → E} {x : E}
    (hj : Tendsto j atTop atTop) (hX : Tendsto X atTop (𝓝 x)) (hx : x ≠ 0) :
    ∀ᶠ n in atTop,
      orbitClip (j n) (X n) * (orbitTaperForm (j n) 0 (X n) (X n))^2 = 1 ∧
      fderiv ℝ (fun y => orbitClip (j n) y * (orbitTaperForm (j n) 0 y y)^2) (X n) = 0 := by
  have hPos : ∀ᶠ n in atTop, 0 < orbitTaperForm (j n) 0 (X n) (X n) :=
    (orbit_taper_diag_tendsto hj hX 0).eventually (Ioi_mem_nhds (orbit_taper_global_pos hx))
  filter_upwards [orbit_clip_eventually_plateau hj hX hx, hPos] with n hPlateau hn
  have hNear : ∀ᶠ y in 𝓝 (X n), 0 < orbitTaperForm (j n) 0 y y :=
    (orbit_taper_diag_continuous (j n) 0).continuousAt.eventually (Ioi_mem_nhds hn)
  have hEq : (fun y : E => orbitClip (j n) y * (orbitTaperForm (j n) 0 y y)^2)
      =ᶠ[𝓝 (X n)] fun _ => (1 : ℝ) := by
    filter_upwards [hPlateau, hNear] with y hy hyPos
    rw [hy, ← mul_pow, inv_mul_cancel₀ hyPos.ne', one_pow]
  exact ⟨hEq.eq_of_nhds,
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (X n)).congr_of_eventuallyEq hEq).fderiv⟩

end QG.Scalar.Dynamics.Einstein
