import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMixed

/-! The mixed integral is jointly continuous in all seven
arguments, with a uniform bound before diagonal restriction. -/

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

private theorem mixed_valid (c : Constants) (j : ℕ) (hℓ : 0 < ℓ)
    (z : Fin 4 → E) (v : Fin 3 → E) : Integrable (orbitMixedDensity c j hℓ z v) :=
  ((orbit_mixed_integral c).choose_spec.2 j hℓ z v).1

private def mixedPlane (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) (z : Fin 4 → E) :
    MultilinearMap ℝ (fun _ : Fin 3 => E) ℝ := by
  refine MultilinearMap.mk' (fun v => ∫ p, orbitMixedDensity c j hℓ z v p) ?_ ?_
  · intro v i x y
    rw [← integral_add (mixed_valid ..) (mixed_valid ..)]
    apply integral_congr_ae
    exact .of_forall fun p => by
      simp only [orbitMixedDensity, MultilinearMap.map_update_add, mul_add]
  · intro v i a x
    simp only [smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by
      simp only [orbitMixedDensity, MultilinearMap.map_update_smul, smul_eq_mul]
      exact mul_left_comm _ _ _

private def mixedForm (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    MultilinearMap ℝ (fun _ : Fin 4 => E) (MultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) := by
  refine MultilinearMap.mk' (mixedPlane c j hℓ) ?_ ?_
  · intro z i x y
    ext v
    change (∫ p, orbitMixedDensity c j hℓ (Function.update z i (x + y)) v p) =
      (∫ p, orbitMixedDensity c j hℓ (Function.update z i x) v p) +
      ∫ p, orbitMixedDensity c j hℓ (Function.update z i y) v p
    rw [← integral_add (mixed_valid ..) (mixed_valid ..)]
    apply integral_congr_ae
    exact .of_forall fun p => by
      simp only [orbitMixedDensity, MultilinearMap.map_update_add, add_mul]
  · intro z i a x
    ext v
    change (∫ p, orbitMixedDensity c j hℓ (Function.update z i (a • x)) v p) =
      a * ∫ p, orbitMixedDensity c j hℓ (Function.update z i x) v p
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by
      simp only [orbitMixedDensity, MultilinearMap.map_update_smul,smul_eq_mul,mul_assoc]

private theorem mixed_norm (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Fin 4 → E) (v : Fin 3 → E),
      ‖mixedForm c j hℓ z v‖ ≤ (C * ∏ i, ‖z i‖) * ∏ i, ‖v i‖ := by
  obtain ⟨A,hA,h⟩ := orbit_mixed_integral c
  obtain ⟨B,hB,hP⟩ := orbit_plane_cost_bound
  refine ⟨A*B,by positivity,fun j ℓ hℓ z v => ?_⟩
  have hw (x y : E) : orbitPairWeight j x y ≤ ‖x‖ * ‖y‖ :=
    (orbit_pair_weight_le j x y).trans (mul_le_mul (orbit_taper_norm_le _ _ _)
      (orbit_taper_norm_le _ _ _) (orbit_taper_norm_nonneg _ _ _) (norm_nonneg _))
  rw [Real.norm_eq_abs]
  refine (h j hℓ z v).2.trans ((mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw _ _) hA) (hw _ _)
      (orbit_pair_weight_nonneg _ _ _) (by positivity))
    (hP j v) (orbit_plane_cost_nonneg _ _) (by positivity)).trans_eq ?_)
  rw [Fin.prod_univ_four]
  ring

/-- Pair slots 0,1 are exterior. Slots 2,3 share the interior
localization with the three arguments of the returned cubic. -/
def orbitAnchorForm (c : Constants) (j : ℕ) (hℓ : 0 < ℓ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E)
      (ContinuousMultilinearMap ℝ (fun _ : Fin 3 => E) ℝ) :=
  (mixedForm c j hℓ).mkContinuousMultilinear (mixed_norm c).choose
    ((mixed_norm c).choose_spec.2 j hℓ)

theorem orbit_anchor_form_apply (c : Constants) (j : ℕ) (hℓ : 0 < ℓ)
    (z : Fin 4 → E) (v : Fin 3 → E) :
    orbitAnchorForm c j hℓ z v = ∫ p, orbitMixedDensity c j hℓ z v p := rfl

theorem orbit_anchor_form_bound (c : Constants) :
    ∃ C ≥ (0:ℝ), ∀ (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) (z : Fin 4 → E) (v : Fin 3 → E),
      |orbitAnchorForm c j hℓ z v| ≤
        C * orbitPairWeight j (z 0) (z 1) * orbitPairWeight j (z 2) (z 3) * orbitPlaneCost j v := by
  obtain ⟨C,hC,h⟩ := orbit_mixed_integral c
  exact ⟨C,hC,fun j _ hℓ z v => (h j hℓ z v).2⟩

end QG.Scalar.Dynamics.Einstein
