import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedLimit

/-! The unlocalized, assigned plane has the same three-ring estimate
as every localized plane, with constants independent of stage. -/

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

theorem orbit_plane_bounds (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ j (z : Fin 3 → E), |orbitProjected c j z| ≤ C * orbitPlaneCost j z ∧
      ∀ {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3), |orbitPlanes c j hℓ p z| ≤ C * orbitPlaneCost j z := by
  obtain ⟨C,hC,h⟩ := orbit_plane_triple_bound c
  refine ⟨C,hC,fun j z => ?_⟩
  have hP {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3) :
      |orbitPlanes c j hℓ p z| ≤ C * orbitPlaneCost j z := by
    rw [orbit_planes_apply]
    exact h j hℓ p _ (fun i => screen_valid (z i))
  refine ⟨?_,hP⟩
  rw [orbit_projected_eq_sum_projection]
  have hT := tendsto_finsetSum (Finset.univ : Finset (Fin 3 → Index j))
    (fun s _ => orbit_plane_form_fixed_tendsto c s 0 z)
  refine le_of_tendsto hT.abs ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ℓ hℓ
  simpa only [dite_eq_left hℓ,orbitPlanes,sum_apply] using hP hℓ 0

theorem orbit_plane_uniform (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ j (z : Fin 3 → E), |orbitProjected c j z| ≤ C * ∏ i, ‖z i‖ ∧
      ∀ {ℓ : ℝ} (hℓ : 0 < ℓ) (p : Space3), |orbitPlanes c j hℓ p z| ≤ C * ∏ i, ‖z i‖ := by
  obtain ⟨C,hC,h⟩ := orbit_plane_bounds c
  obtain ⟨D,hD,hB⟩ := orbit_plane_cost_bound
  refine ⟨C*D,by positivity,fun j z => ?_⟩
  have hZ := (mul_le_mul_of_nonneg_left (hB j z) hC).trans_eq (mul_assoc C D _).symm
  exact ⟨(h j z).1.trans hZ, fun hℓ p => ((h j z).2 hℓ p).trans hZ⟩

end QG.Scalar.Dynamics.Einstein
