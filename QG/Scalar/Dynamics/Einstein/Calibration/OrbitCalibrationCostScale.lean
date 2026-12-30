import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTestCosts
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRingScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointScale

/-! Restoring the square root in the energy dilation. The two
costs have degrees two and one in the centre, respectively. -/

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

private theorem real_rep_smul (a : ℝ) (x : E) :
    frameRep (a • x : E) =ᵐ[volume] a • frameRep x :=
  frameRep_smul (a : ℂ) x

theorem orbit_gradient_cost_scale (j : ℕ) (a : ℝ) (x v : E) :
    orbitGradientCost j (a • x) v = a^2 * orbitGradientCost j x v := by
  dsimp only [orbitGradientCost]
  rw [orbit_joint_weight_smul_left,
    orbit_anchor_mass_congr j (real_rep_smul a x),orbit_third_mass_congr j (real_rep_smul a x),
    orbit_anchor_mass_smul j a (screen_valid x),orbit_third_mass_smul j a (screen_valid x),
    ← sq_abs a]
  ring

theorem orbit_hessian_cost_scale (j : ℕ) (a : ℝ) (x w v : E) :
    orbitHessianCost j (a • x) w v = |a| * orbitHessianCost j x w v := by
  dsimp only [orbitHessianCost]
  rw [orbit_joint_weight_smul_left,
    orbit_anchor_mass_congr j (real_rep_smul a x),orbit_third_mass_congr j (real_rep_smul a x),
    orbit_anchor_mass_smul j a (screen_valid x),orbit_third_mass_smul j a (screen_valid x)]
  ring

end QG.Scalar.Dynamics.Einstein
