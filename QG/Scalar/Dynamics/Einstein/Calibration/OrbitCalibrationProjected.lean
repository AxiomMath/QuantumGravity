import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneProjection
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneCut

/-! The sum of the assigned plane forms on the physical screen. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open private orbitPlaneContinuous from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneProjection
open private orbit_calibration_cut_valid from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

/-- The continuous cubic obtained by summing the fixed-stage assignments. -/
def orbitProjected (c : Constants) (j : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ :=
  ∑ s : Fin 3 → Index j, orbitPlaneContinuous c s

private theorem orbit_plane_continuous_eq_projection {j : ℕ} (c : Constants)
    (s : Fin 3 → Index j) (z : Fin 3 → E) :
    orbitPlaneContinuous c s z = orbitPlaneProjection c s z := by
  rw [orbit_plane_projection_apply]
  let u (t : Fin 3) := frameRep (z t)
  let w (t : Fin 3) := weightAmp (responseCalibrationChi (radius (s t))) (u t)
  have h (t : Fin 3) (k : Space3) (hk : k ∈ annulus (s t)) : u t k = w t k := by
    have hχ : responseCalibrationChi (radius (s t)) k = 1 := indicator_of_mem hk _
    simp only [w, weightAmp, hχ, Complex.ofReal_one, one_smul]
  exact congrArg Complex.re (orbit_calibration_plane_cut_congr s c u w
    (fun t => screen_valid (z t))
    (fun t => orbit_calibration_cut_valid (radius (s t)) (screen_valid (z t))) h)

/-- The sum can be evaluated using the annular projection in each assignment. -/
theorem orbit_projected_eq_sum_projection (c : Constants) (j : ℕ) (z : Fin 3 → E) :
    orbitProjected c j z = ∑ s : Fin 3 → Index j, orbitPlaneProjection c s z := by
  rw [orbitProjected, sum_apply]
  exact Finset.sum_congr rfl fun s _ => orbit_plane_continuous_eq_projection c s z

/-- The assigned masks already enforce annular locality in each summand. -/
theorem orbit_projected_apply (c : Constants) (j : ℕ) (z : Fin 3 → E) :
    orbitProjected c j z =
      ∑ s : Fin 3 → Index j, (((assignedMask s).term c).form
        (fun t => coordinates 0 (frameRep (z t)))).re := by
  rw [orbitProjected, sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

end QG.Scalar.Dynamics.Einstein
