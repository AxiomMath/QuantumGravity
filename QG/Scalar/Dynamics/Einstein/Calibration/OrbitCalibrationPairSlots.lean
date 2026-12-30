import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairForm

/-! Pair weights with one or two slots varied. A test in the
same pair as the other variation keeps the joint annular weight. -/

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

theorem orbit_pair_weight_symm (j : ℕ) (x y : E) :
    orbitPairWeight j x y = orbitPairWeight j y x := orbit_pair_cost_symm j _ _

theorem orbit_pair_weight_diag (j : ℕ) (x : E) :
    orbitPairWeight j x x = orbitTaperNorm j 0 x ^ 2 := by
  unfold orbitPairWeight orbitPairCost orbitTaperNorm
  simp_rw [← pow_two]
  exact orbit_calibration_pair_mass (screen_valid x)

theorem orbit_pair_weight_test (j : ℕ) (x w : E) :
    orbitPairWeight j x w ≤ orbitTaperNorm j 0 x * ‖w‖ :=
  (orbit_pair_weight_le _ _ _).trans
    (mul_le_mul_of_nonneg_left (orbit_taper_norm_le _ _ _) (orbit_taper_norm_nonneg _ _ _))

theorem orbit_single_pair (j : ℕ) (x v : E) (i : Fin 4) :
    let z := orbitSlot x i v
    orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) =
      orbitTaperNorm j 0 x ^ 2 * orbitPairWeight j x v := by
  intro z
  have h := orbit_pair_weight_symm j v x
  fin_cases i <;> norm_num [z,orbitSlot,Function.update,h,orbit_pair_weight_diag,mul_comm]

theorem orbit_double_pair (j : ℕ) (x v w : E) (i k : Fin 4) (hne : k ≠ i) :
    let z := Function.update (orbitSlot x i v) k w
    let a := orbitTaperNorm j 0 x
    orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) ≤
      a^2 * orbitPairWeight j v w + a * orbitPairWeight j x v * ‖w‖ := by
  intro z a
  have h₁ : orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) =
      a^2 * orbitPairWeight j v w ∨
      orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) =
      orbitPairWeight j x v * orbitPairWeight j x w := by
    have hv := orbit_pair_weight_symm j v x
    have hw := orbit_pair_weight_symm j w x
    have hvw := orbit_pair_weight_symm j w v
    fin_cases i <;> fin_cases k <;> first
      | exact (hne rfl).elim
      | norm_num [z,a,orbitSlot,Function.update,hv,hw,hvw,orbit_pair_weight_diag,mul_comm]
  have ha := orbit_taper_norm_nonneg j 0 x
  have hv := orbit_pair_weight_nonneg j x v
  rcases h₁ with h|h <;> rw [h]
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hv) (norm_nonneg _))
  · refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (orbit_pair_weight_nonneg _ _ _)) ?_
    exact (mul_le_mul_of_nonneg_left (orbit_pair_weight_test j x w) hv).trans_eq
      (by dsimp only [a]; ring)

end QG.Scalar.Dynamics.Einstein
