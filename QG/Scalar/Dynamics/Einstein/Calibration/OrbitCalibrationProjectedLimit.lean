import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjected
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMixed

/-! Fixed-stage width limits of the projected cubic. -/

noncomputable section

open Filter
open scoped BigOperators Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

/-- The fixed-stage localized plane sum converges to its projected form
with one moving unit-ball input and the other two inputs fixed. -/
theorem orbit_projected_limit (c : Constants) (j : ℕ) (p : Space3) (x : E) (i : Fin 3)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ 1) :
    Tendsto (fun n => orbitPlanes c j (hl n) p (orbitSlot x i (v n)) -
      orbitProjected c j (orbitSlot x i (v n))) atTop (𝓝 0) := by
  let z (n : ℕ) := orbitSlot x i (v n)
  have hTerm (s : Fin 3 → Index j) :
      Tendsto (fun n => orbitPlaneForm c s (hl n) p (z n) - orbitPlaneProjection c s (z n))
        atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hℓ.eventually (orbit_plane_form_open_slot_limit c s p
      (fun _ => x) i (half_pos hε))] with n hn
    rw [Real.dist_eq, sub_zero]
    exact ((hn (hl n) (v n)).trans
      (mul_le_of_le_one_right (half_pos hε).le (hv n))).trans_lt (half_lt_self hε)
  change Tendsto (fun n => orbitPlanes c j (hl n) p (z n) - orbitProjected c j (z n))
    atTop (𝓝 0)
  simp_rw [orbitPlanes, sum_apply, orbit_projected_eq_sum_projection, ← Finset.sum_sub_distrib]
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (Finset.univ : Finset (Fin 3 → Index j)) fun s _ => hTerm s)

/-- The same width limit for a fixed diagonal input. -/
theorem orbit_projected_diag_limit (c : Constants) (j : ℕ) (p : Space3) (x : E)
    {ℓ : ℕ → ℝ} (hl : ∀ n, 0 < ℓ n) (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun n => orbitPlanes c j (hl n) p (fun _ => x)) atTop
      (𝓝 (orbitProjected c j (fun _ => x))) := by
  simp_rw [orbitPlanes, sum_apply, orbit_projected_eq_sum_projection]
  refine tendsto_finsetSum _ fun s _ => ?_
  refine ((orbit_plane_form_diagonal_tendsto c s p x).comp hℓ).congr' ?_
  exact Eventually.of_forall fun n => by rw [Function.comp_apply, dite_eq_left (hl n)]

end QG.Scalar.Dynamics.Einstein
