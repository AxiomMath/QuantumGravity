import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPolynomial
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPairSlots
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPower

/-! The unnormalized integral with three open cubic arguments.
All sizes below retain the two annuli of a polarized pair. -/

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

/-- The input variation w differentiates the functional tested on v. -/
abbrev orbitSecond {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : X → V) (x w v : X) : V :=
  fderiv ℝ (fderiv ℝ F) x w v

def orbitBare (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) : E → E [×3]→L[ℝ] ℝ :=
  orbitPower (orbitAnchorForm c j hℓ)

theorem orbit_bare_smooth (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) : ContDiff ℝ ∞ (orbitBare c j hℓ) :=
  orbit_power_smooth _

theorem orbit_slot_sum_bound {n : ℕ} {f : Fin n → ℝ} {K : ℝ} (h : ∀ i, |f i| ≤ K) :
    |∑ i, f i| ≤ n * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

set_option backward.defeqAttrib.useBackward true in
theorem orbit_bare_first (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (x v : E) :
    fderiv ℝ (orbitBare c j hℓ) x v =
      ∑ i, orbitAnchorForm c j hℓ (orbitSlot x i v) := by
  rw [orbitBare,orbit_power_first]

set_option backward.defeqAttrib.useBackward true in
theorem orbit_bare_second (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (x w v : E) :
    orbitSecond (orbitBare c j hℓ) x w v =
      ∑ i, ∑ k, if k = i then 0 else
        orbitAnchorForm c j hℓ (Function.update (orbitSlot x i v) k w) := by
  rw [orbitBare,orbitSecond,orbit_power_second]

theorem orbit_bare_bounds (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x v w : E) (z : Fin 3 → E),
      let a := orbitTaperNorm j 0 x
      let D := orbitPlaneCost j z
      let P := orbitBare c j hℓ
      |P x z| ≤ C * a^4 * D ∧
      |fderiv ℝ P x v z| ≤ 4 * C * a^2 * orbitPairWeight j x v * D ∧
      |fderiv ℝ P x w z| ≤ 4 * C * a^3 * ‖w‖ * D ∧
      |orbitSecond P x w v z| ≤
        16 * C * (a^2 * orbitPairWeight j v w + a * orbitPairWeight j x v * ‖w‖) * D := by
  obtain ⟨C,hC,h⟩ := orbit_anchor_form_bound c
  refine ⟨C,hC,?_⟩
  intro j ℓ hℓ x v w z a D P
  let T := orbitAnchorForm c j hℓ
  have ha : 0 ≤ a := orbit_taper_norm_nonneg _ _ _
  have hD : 0 ≤ D := orbit_plane_cost_nonneg _ _
  have hSingle (u : E) :
      |fderiv ℝ P x u z| ≤ 4 * C * a^2 * orbitPairWeight j x u * D := by
    have h₁ : fderiv ℝ P x u = ∑ i, T (orbitSlot x i u) :=
      orbit_bare_first c j hℓ x u
    rw [h₁, sum_apply]
    have hi (i : Fin 4) : |T (orbitSlot x i u) z| ≤ C * (a^2 * orbitPairWeight j x u) * D := by
      refine (h j hℓ _ z).trans_eq ?_
      rw [mul_assoc C, orbit_single_pair]
    exact (orbit_slot_sum_bound hi).trans_eq (by norm_num; ring)
  refine ⟨?_,hSingle v,?_,?_⟩
  · refine (h j hℓ (fun _ => x) z).trans_eq ?_
    rw [orbit_pair_weight_diag]
    dsimp only [a,D]
    ring
  · refine (hSingle w).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (orbit_pair_weight_test j x w) (by positivity)) hD).trans_eq ?_)
    dsimp only [a]
    ring
  let S := a^2 * orbitPairWeight j v w + a * orbitPairWeight j x v * ‖w‖
  have hS : 0 ≤ S := add_nonneg (mul_nonneg (sq_nonneg _) (orbit_pair_weight_nonneg _ _ _))
    (mul_nonneg (mul_nonneg ha (orbit_pair_weight_nonneg _ _ _)) (norm_nonneg _))
  let U (i k : Fin 4) := if k = i then 0 else T (Function.update (orbitSlot x i v) k w)
  have hu (i k : Fin 4) : |U i k z| ≤ C * S * D := by
    unfold U
    split
    · rw [zero_apply,abs_zero]
      positivity
    · rename_i hk
      refine (h j hℓ _ z).trans ?_
      rw [mul_assoc C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (orbit_double_pair j x v w i k hk) hC) hD
  have h₂ : orbitSecond P x w v = ∑ i, ∑ k, U i k :=
    orbit_bare_second c j hℓ x w v
  rw [h₂]
  simp only [sum_apply]
  exact (orbit_slot_sum_bound (fun i => orbit_slot_sum_bound (hu i))).trans_eq
    (by change (4:ℕ) * ((4:ℕ) * (C*S*D)) = 16*C*S*D; push_cast; ring)

end QG.Scalar.Dynamics.Einstein
