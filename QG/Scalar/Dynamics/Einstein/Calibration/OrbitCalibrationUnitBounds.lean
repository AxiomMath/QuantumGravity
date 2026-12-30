import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTestCosts

/-! Both variations of the installed Hamiltonian. No band density
or lower bound on either reading enters the constants. -/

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

private theorem pay_variation {a C M p q R z : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (h : a * |z| ≤ C * p * q) (hb : p*q ≤ a*(M*R)) :
    |z| ≤ C*M*R := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_assoc C] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hb hC).trans_eq (by ring))

private theorem unit_sums {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X [×3]→L[ℝ] ℝ} (hF : ContDiff ℝ ∞ F) (x w v : X)
    {G D : ℝ} (hg : 0 ≤ G) (hd : 0 ≤ D)
    (hg₀ : |fderiv ℝ F x v (fun _ => x)| ≤ G)
    (hg₁ : ∀ i, |F x (orbitSlot x i v)| ≤ G)
    (hd₀ : |orbitSecond F x w v (fun _ => x)| ≤ D)
    (hd₁ : ∀ k, |fderiv ℝ F x v (orbitSlot x k w)| ≤ D)
    (hd₂ : ∀ i, |fderiv ℝ F x w (orbitSlot x i v)| ≤ D)
    (hd₃ : ∀ i k, k ≠ i → |F x (Function.update (orbitSlot x i v) k w)| ≤ D) :
    |fderiv ℝ (orbitDiagonal F) x v| ≤ 16*G ∧
    |fderiv ℝ (fderiv ℝ (orbitDiagonal F)) x w v| ≤ 16*D := by
  have hi (i k : Fin 3) :
      |if k = i then 0 else F x (Function.update (orbitSlot x i v) k w)| ≤ D := by
    split
    · rwa [abs_zero]
    · exact hd₃ i k ‹_›
  rw [orbit_diagonal_first hF,orbit_diagonal_second hF]
  constructor
  · refine (abs_add_le _ _).trans ((add_le_add hg₀ (orbit_slot_sum_bound hg₁)).trans ?_)
    push_cast
    linarith
  · refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add hd₀ (orbit_slot_sum_bound hd₁)))
      (orbit_slot_sum_bound fun i => (abs_add_le _ _).trans
        (add_le_add (hd₂ i) (orbit_slot_sum_bound (hi i))))).trans_eq ?_)
    push_cast
    ring

/-- The bound is uniform in the width, stage, centre, input w and
output test v. The two open high slots retain their individual masses. -/
theorem orbit_unit_derivative_bounds (c : Constants) :
    ∃ K ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x w v : E),
      let S := orbitUnit c j hℓ
      |fderiv ℝ S x v| ≤ K * orbitGradientCost j x v ∧
      |fderiv ℝ (fderiv ℝ S) x w v| ≤ K * orbitHessianCost j x w v := by
  obtain ⟨C,hC,h⟩ := orbit_normalized_bounds c
  obtain ⟨M,hM,hT⟩ := orbit_test_costs
  refine ⟨16*(C*M),by positivity,?_⟩
  intro j ℓ hℓ x w v S
  have hG := orbit_gradient_cost_nonneg j x v
  have hD := orbit_hessian_cost_nonneg j x w v
  rcases (orbit_taper_norm_nonneg j 0 x).eq_or_lt with he|ha
  · obtain ⟨h₀,h₁⟩ := orbit_unit_empty c j hℓ x he.symm
    simp only [S,h₀,h₁,zero_apply,abs_zero]
    exact ⟨by positivity,by positivity⟩
  obtain ⟨g₀,g₁,d₀,d₁,d₂,d₃⟩ := hT j x w v
  have hF := h j hℓ x v w
  rw [mul_assoc (16:ℝ),mul_assoc (16:ℝ)]
  refine unit_sums (orbit_normalized_smooth c j hℓ) x w v (by positivity) (by positivity)
    (pay_variation (pow_pos ha 2) hC (hF _).2.1 g₀) ?_
    (pay_variation (pow_pos ha 3) hC (hF _).2.2.2 d₀)
    (fun k => pay_variation (pow_pos ha 2) hC (hF _).2.1 (d₁ k))
    (fun i => pay_variation ha hC (hF _).2.2.1 (d₂ i)) ?_
  · exact fun i => (hF _).1.trans ((mul_le_mul_of_nonneg_left (g₁ i) hC).trans_eq
      (mul_assoc _ _ _).symm)
  · exact fun i k hk => (hF _).1.trans ((mul_le_mul_of_nonneg_left (d₃ i k hk) hC).trans_eq
      (mul_assoc _ _ _).symm)

end QG.Scalar.Dynamics.Einstein
