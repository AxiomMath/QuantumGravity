import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDyad
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnitBounds
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationCostScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTest

/-! In physical energy coordinates both tests cost exactly √B
times their respective unit-scale prices. No growth in the
stage or the localization width is needed. -/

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

variable {B : ℝ}

private theorem cancel_first_scale (hB : 0 < B) (C P : ℝ) :
    (B⁻¹)^2 * (Real.sqrt B * (B * (C * (B*P)))) = C * (Real.sqrt B * P) := by
  field_simp

private theorem cancel_second_scale (hB : 0 < B) (C P : ℝ) :
    (B⁻¹)^2 * (Real.sqrt B * (Real.sqrt B * (B * (C * (Real.sqrt B*P))))) =
      C * (Real.sqrt B * P) := by
  rw [← mul_assoc (Real.sqrt B) (Real.sqrt B), Real.mul_self_sqrt hB.le]
  field_simp

theorem orbit_dyad_test_bounds (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ B : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B) (x w v : E),
      let S := orbitDyad c j hℓ hB
      let y := orbitDilate hB x
      let u := orbitDilate hB w
      let t := orbitTest hB v
      |fderiv ℝ S x v| ≤ C * (Real.sqrt B * orbitGradientCost j y t) ∧
      |fderiv ℝ (fderiv ℝ S) x w v| ≤ C * (Real.sqrt B * orbitHessianCost j y u t) := by
  obtain ⟨C,hC,h⟩ := orbit_unit_derivative_bounds c
  refine ⟨C,hC,?_⟩
  intro j ℓ B hℓ hB x w v S y u t
  obtain ⟨h₁,h₂⟩ := h j hℓ (Real.sqrt B • y) u t
  rw [orbit_gradient_cost_scale,Real.sq_sqrt hB.le] at h₁
  rw [orbit_hessian_cost_scale,abs_of_nonneg (Real.sqrt_nonneg _)] at h₂
  have hs := Real.sqrt_nonneg B
  dsimp only [S]
  rw [orbit_dyad_first,orbit_dyad_second,orbit_test_scale hB v]
  simp only [map_smul,smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs,abs_of_pos hB,
    abs_of_nonneg (sq_nonneg B⁻¹)]
  constructor
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₁ hB.le) hs) (sq_nonneg _)).trans_eq (cancel_first_scale hB _ _)
  · rw [mul_left_comm B (Real.sqrt B)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ hB.le) hs) hs) (sq_nonneg _)).trans_eq
        (cancel_second_scale hB _ _)

end QG.Scalar.Dynamics.Einstein
