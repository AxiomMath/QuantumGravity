import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairForm
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClip

/-! The joint bound for an annular pair and the two polarized readings. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open Fields Boson

set_option autoImplicit false

def orbitJointWeight (j : ℕ) (x v : ↥screenSpace) : ℝ :=
  orbitPairWeight j x v + orbitTaperCross j x v

theorem orbit_joint_weight_nonneg (j : ℕ) (x v : ↥screenSpace) : 0 ≤ orbitJointWeight j x v :=
  add_nonneg (orbit_pair_weight_nonneg j x v) (orbit_taper_cross_nonneg j x v)

theorem orbit_joint_weight_symm (j : ℕ) (x v : ↥screenSpace) :
    orbitJointWeight j x v = orbitJointWeight j v x := by
  unfold orbitJointWeight orbitTaperCross
  rw [show orbitPairWeight j x v = orbitPairWeight j v x from
    orbit_pair_cost_symm j (frameRep x) (frameRep v)]
  rw [orbit_taper_form_symm j 0 x v, orbit_taper_form_symm j 1 x v]

end QG.Scalar.Dynamics.Einstein
