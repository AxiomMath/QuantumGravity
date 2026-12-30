import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationChord
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGradientOrder
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationUnitBounds

/-! Continuity of the tested unit gradient, uniformly in the stage and width. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private gradient_chord from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationChord

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
local notation "H" => fun j (x : E) => orbitAnchorMass j (frameRep x)
local notation "U" => fun j (x : E) => orbitThirdMass j (frameRep x)

private theorem orbit_joint_weight_screen_bound (j : ℕ) (x v : E) :
    orbitJointWeight j x v ≤ 3 * ‖x‖ * ‖v‖ := by
  have hPair : orbitPairWeight j x v ≤ ‖x‖ * ‖v‖ :=
    (orbit_pair_weight_le j x v).trans
      (mul_le_mul (orbit_taper_norm_le j 0 x) (orbit_taper_norm_le j 0 v)
        (orbit_taper_norm_nonneg j 0 v) (norm_nonneg x))
  unfold orbitJointWeight orbitTaperCross
  linarith [orbit_taper_form_screen_bound j 0 x v, orbit_taper_form_screen_bound j 1 x v]

private theorem orbit_hessian_cost_screen_bound :
    ∃ D ≥ (0 : ℝ), ∀ j (x w v : E), orbitHessianCost j x w v ≤ D * ‖x‖ * ‖w‖ * ‖v‖ := by
  obtain ⟨K, hK, hRing⟩ := orbit_ring_screen_bound
  refine ⟨3*K + 3 + 2*K^2 + K^3, by positivity, fun j x w v => ?_⟩
  have hMass (z : E) : H j z ≤ K * ‖z‖ ∧ U j z ≤ K * ‖z‖ := by
    simpa only [orbit_screen_norm z] using hRing j (screen_valid z)
  have hx := (hMass x).1
  have hv := (hMass v).1
  have hw := (hMass w).1
  have h₁ := mul_le_mul hx (orbit_joint_weight_screen_bound j v w)
    (orbit_joint_weight_nonneg j v w) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (orbit_joint_weight_screen_bound j x v) (norm_nonneg w)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul hx (add_le_add hv (hMass v).2)
      (add_nonneg (orbit_anchor_mass_nonneg j _) (orbit_third_mass_nonneg j _)) (by positivity))
    (norm_nonneg w)
  have h₄ := mul_le_mul (mul_le_mul hv hw (orbit_anchor_mass_nonneg j _) (by positivity))
    (hMass x).2 (orbit_third_mass_nonneg j _) (by positivity)
  unfold orbitHessianCost
  exact (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄).trans_eq (by ring)

/-- The tested first variation is locally Lipschitz on the screen, with one
constant for all stages and positive widths. -/
theorem orbit_unit_equicontinuous (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (x y v : E),
      |fderiv ℝ (orbitUnit c j hℓ) x v - fderiv ℝ (orbitUnit c j hℓ) y v| ≤
        C * (‖x‖ + ‖y‖) * ‖x-y‖ * ‖v‖ := by
  obtain ⟨K, hK, hUnit⟩ := orbit_unit_derivative_bounds c
  obtain ⟨D, hD, hCost⟩ := orbit_hessian_cost_screen_bound
  refine ⟨K*D, by positivity, fun j ℓ hℓ x y v => ?_⟩
  obtain ⟨t, ht, hChord⟩ := gradient_chord (orbit_unit_smooth c j hℓ) x y v
  let z := t • x + (1-t) • y
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  have hz : ‖z‖ ≤ ‖x‖ + ‖y‖ := calc
    _ ≤ ‖t • x‖ + ‖(1-t) • y‖ := norm_add_le _ _
    _ = t * ‖x‖ + (1-t) * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le, abs_of_nonneg ht']
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (norm_nonneg x) ht.2.le)
      (mul_le_of_le_one_left (norm_nonneg y) (by linarith [ht.1]))
  change fderiv ℝ (orbitUnit c j hℓ) x v - fderiv ℝ (orbitUnit c j hℓ) y v = _ at hChord
  rw [hChord]
  calc
    _ ≤ K * orbitHessianCost j z (x-y) v := (hUnit j hℓ z (x-y) v).2
    _ ≤ K * (D * ‖z‖ * ‖x-y‖ * ‖v‖) := mul_le_mul_of_nonneg_left (hCost j z (x-y) v) hK
    _ = (K*D) * ‖z‖ * ‖x-y‖ * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (mul_nonneg hK hD)) (norm_nonneg _))
      (norm_nonneg _)

theorem orbit_unit_fderiv_zero (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (v : E) :
    fderiv ℝ (orbitUnit c j hℓ) 0 v = 0 := by
  have hNorm : orbitTaperNorm j 0 (0 : E) = 0 :=
    le_antisymm ((orbit_taper_norm_le j 0 (0 : E)).trans_eq norm_zero) (orbit_taper_norm_nonneg _ _ _)
  rw [(orbit_unit_empty c j hℓ 0 hNorm).1, zero_apply]

end QG.Scalar.Dynamics.Einstein
