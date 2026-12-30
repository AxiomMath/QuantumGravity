import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationScreen

/-! On independent inputs the two large annuli may occupy any
two ordered cubic slots. Keep this dependence when testing derivatives. -/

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

def orbitPlaneCost (j : ℕ) (v : Fin 3 → E) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 3), orbitAnchorMass j (frameRep (v (σ 0))) *
    orbitAnchorMass j (frameRep (v (σ 1))) * orbitThirdMass j (frameRep (v (σ 2)))

theorem orbit_plane_cost_nonneg (j : ℕ) (v : Fin 3 → E) : 0 ≤ orbitPlaneCost j v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (orbit_anchor_mass_nonneg _ _) (orbit_anchor_mass_nonneg _ _))
      (orbit_third_mass_nonneg _ _)

theorem orbit_plane_cost_bound : ∃ C ≥ (0:ℝ), ∀ (j : ℕ) (v : Fin 3 → E),
    orbitPlaneCost j v ≤ C * ∏ i, ‖v i‖ := by
  obtain ⟨C,hC,h⟩ := orbit_calibration_ring_bounds
  refine ⟨(Fintype.card (Equiv.Perm (Fin 3)):ℝ) * C^3,by positivity,fun j v => ?_⟩
  have hA (x : E) : orbitAnchorMass j (frameRep x) ≤ C * ‖x‖ :=
    (h j _ (screen_valid x)).1.trans (mul_le_mul_of_nonneg_left (orbit_taper_norm_le j 0 x) hC)
  have hU (x : E) : orbitThirdMass j (frameRep x) ≤ C * ‖x‖ :=
    (h j _ (screen_valid x)).2.trans (mul_le_mul_of_nonneg_left (orbit_taper_norm_le j 0 x) hC)
  rw [mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← Equiv.prod_comp σ (fun i => ‖v i‖), Fin.prod_univ_three]
  refine (mul_le_mul (mul_le_mul (hA _) (hA _) (orbit_anchor_mass_nonneg _ _) (by positivity))
    (hU _) (orbit_third_mass_nonneg _ _) (by positivity)).trans_eq ?_
  ring

end QG.Scalar.Dynamics.Einstein
