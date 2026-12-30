import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPrices
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointWeight

/-! The two tested costs of the normalized diagonal.
The differentiated pair keeps the two variations together. -/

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

local notation "H" => fun j (x : E) => orbitAnchorMass j (frameRep x)
local notation "U" => fun j (x : E) => orbitThirdMass j (frameRep x)

def orbitGradientCost (j : ℕ) (x v : E) : ℝ :=
  orbitJointWeight j x v * H j x + H j v * H j x * U j x + H j x ^ 2 * U j v

def orbitHessianCost (j : ℕ) (x w v : E) : ℝ :=
  H j x * orbitJointWeight j v w + orbitJointWeight j x v * ‖w‖ +
    H j x * (H j v + U j v) * ‖w‖ + H j v * H j w * U j x

theorem orbit_gradient_cost_nonneg (j : ℕ) (x v : E) : 0 ≤ orbitGradientCost j x v := by
  have h₀ := orbit_anchor_mass_nonneg j (frameRep x)
  have h₁ := orbit_anchor_mass_nonneg j (frameRep v)
  have h₂ := orbit_third_mass_nonneg j (frameRep x)
  have h₃ := orbit_third_mass_nonneg j (frameRep v)
  have h₄ := orbit_joint_weight_nonneg j x v
  unfold orbitGradientCost
  positivity

theorem orbit_hessian_cost_nonneg (j : ℕ) (x w v : E) : 0 ≤ orbitHessianCost j x w v := by
  have h₀ := orbit_anchor_mass_nonneg j (frameRep x)
  have h₁ := orbit_anchor_mass_nonneg j (frameRep v)
  have h₂ := orbit_third_mass_nonneg j (frameRep x)
  have h₃ := orbit_third_mass_nonneg j (frameRep v)
  have h₄ := orbit_joint_weight_nonneg j x v
  have h₅ := orbit_joint_weight_nonneg j v w
  have h₆ := orbit_anchor_mass_nonneg j (frameRep w)
  unfold orbitHessianCost
  positivity

theorem orbit_test_costs :
    ∃ M ≥ (0:ℝ), ∀ (j : ℕ) (x w v : E),
      let a := orbitTaperNorm j 0 x
      let G := orbitGradientCost j x v
      let D := orbitHessianCost j x w v
      orbitJointWeight j x v * orbitPlaneCost j (fun _ => x) ≤ a^2 * (M*G) ∧
      (∀ i : Fin 3, orbitPlaneCost j (orbitSlot x i v) ≤ M*G) ∧
      (a * orbitJointWeight j v w + orbitJointWeight j x v * ‖w‖) *
        orbitPlaneCost j (fun _ => x) ≤ a^3 * (M*D) ∧
      (∀ i : Fin 3, orbitJointWeight j x v * orbitPlaneCost j (orbitSlot x i w) ≤ a^2 * (M*D)) ∧
      (∀ i : Fin 3, ‖w‖ * orbitPlaneCost j (orbitSlot x i v) ≤ a * (M*D)) ∧
      ∀ i k : Fin 3, k ≠ i → orbitPlaneCost j (Function.update (orbitSlot x i v) k w) ≤ M*D := by
  obtain ⟨K,hK,h⟩ := orbit_calibration_ring_bounds
  refine ⟨18*(1+K+K^2+K^3),by positivity,?_⟩
  intro j x w v a G D
  obtain ⟨hH,hU⟩ := h j _ (screen_valid x)
  obtain ⟨hw,ht⟩ := h j _ (screen_valid w)
  have he := mul_le_mul_of_nonneg_left (orbit_taper_norm_le j 0 w) hK
  have hj := orbit_joint_weight_nonneg j x v
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := orbit_plane_payment hK (orbit_taper_norm_nonneg j 0 x)
    (orbit_anchor_mass_nonneg j (frameRep x)) (orbit_third_mass_nonneg j (frameRep x))
    (orbit_anchor_mass_nonneg j (frameRep v)) (orbit_third_mass_nonneg j (frameRep v))
    (orbit_anchor_mass_nonneg j (frameRep w)) (orbit_third_mass_nonneg j (frameRep w))
    (norm_nonneg w) hj (orbit_joint_weight_nonneg j v w) hH hU (hw.trans he) (ht.trans he)
  rw [orbit_cost_same]
  exact ⟨h₀,fun i => (orbit_cost_single j x v i).trans h₁,h₂,
    fun i => (mul_le_mul_of_nonneg_left (orbit_cost_single j x w i) hj).trans h₃,
    fun i => (mul_le_mul_of_nonneg_left (orbit_cost_single j x v i) (norm_nonneg w)).trans h₄,
    fun i k hk => (orbit_cost_double j x v w i k hk).trans h₅⟩

end QG.Scalar.Dynamics.Einstein
