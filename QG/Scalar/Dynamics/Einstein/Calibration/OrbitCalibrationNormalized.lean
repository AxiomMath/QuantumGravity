import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBare
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPayment
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointWeight

/-! Uniform two-derivative payment of the paired part of the
normalized Hamiltonian. All three cubic arguments are still free. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

def orbitNormalized (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) : E → E [×3]→L[ℝ] ℝ :=
  orbitClip j • orbitBare c j hℓ

theorem orbit_normalized_smooth (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (orbitNormalized c j hℓ) :=
  (orbit_clip_smooth j).smul (orbit_bare_smooth c j hℓ)

set_option backward.defeqAttrib.useBackward true in
theorem orbit_normalized_bounds (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x v w : E) (z : Fin 3 → E),
      let a := orbitTaperNorm j 0 x
      let D := orbitPlaneCost j z
      let F := orbitNormalized c j hℓ
      |F x z| ≤ C * D ∧
      a^2 * |fderiv ℝ F x v z| ≤ C * orbitJointWeight j x v * D ∧
      a * |fderiv ℝ F x w z| ≤ C * ‖w‖ * D ∧
      a^3 * |orbitSecond F x w v z| ≤
        C * (a * orbitJointWeight j v w + orbitJointWeight j x v * ‖w‖) * D := by
  obtain ⟨A,hA,hR⟩ := orbit_clip_derivative_bounds
  obtain ⟨B,hB,hP⟩ := orbit_bare_bounds c
  refine ⟨25*A*B,by positivity,fun j ℓ hℓ x v w z => ?_⟩
  obtain ⟨hr,hrw,hrv,hrwv⟩ := hR j x v w
  obtain ⟨hp,hpv,hpw,hpwv⟩ := hP j hℓ x v w z
  have h := orbit_calibration_payment hA hB (orbit_taper_norm_nonneg j 0 x)
    (orbit_plane_cost_nonneg j z) (orbit_pair_weight_nonneg j x v)
    (orbit_taper_cross_nonneg j x v) (orbit_pair_weight_nonneg j v w)
    (orbit_taper_cross_nonneg j v w) (norm_nonneg w) hr hrw hrv hrwv hp hpv hpw hpwv
  have h₁ := orbit_smul_first (orbit_clip_smooth j) (orbit_bare_smooth c j hℓ) x
  have h₂ := orbit_smul_second (orbit_clip_smooth j) (orbit_bare_smooth c j hℓ) x v w
  simp only [orbitSecond,orbitNormalized,h₁,h₂,add_apply,smul_apply,smul_eq_mul]
  exact h

end QG.Scalar.Dynamics.Einstein
