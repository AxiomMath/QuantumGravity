import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinPairSlots
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationInnerIntegral
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinOuter
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinWave
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPolynomial

/-! An open pair slot supported on a thin momentum set gains its square-root volume. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

private theorem orbit_thin_pairs_integral (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (x : E) (i : Fin 4) {v : Amp} (hv : Amplitude v) {A : Set Space3},
      MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      let f := fun p => orbitPairs j hℓ p (orbitSlot x i (orbitPoint hv))
      Integrable f ∧ (∫ p, |f p|) ≤ C * Real.sqrt (volume.real A) * normAmp v * ‖x‖ ^ 3 := by
  obtain ⟨Cₒ, hCₒ, hOThin⟩ := orbit_outer_sum_thin j
  obtain ⟨Cᵢ, hCᵢ, hIThin⟩ := orbit_calibration_thin_inner_sum j hℓ
  obtain ⟨Mᵢ, hMᵢ, hIMass⟩ := orbit_inner_sum_integral j hℓ
  refine ⟨Cₒ * Mᵢ + Cᵢ, by positivity, ?_⟩
  intro x i v hv A hA hVol hs f
  let z := frameRep x
  have hz : Amplitude z := screen_valid x
  let δ := Real.sqrt (volume.real A) * normAmp v
  have hδ : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let O := orbitOuterSum j z z
  let I (p : Space3) := ∑ t : Index j, orbitInnerPair t ℓ z z p
  have hI₀ (p : Space3) : 0 ≤ I p := Finset.sum_nonneg fun t _ => by
    rw [orbit_inner_pair_diag t hℓ hz]
    exact sq_nonneg _
  have hF : Integrable f := (orbit_pairs_bound j hℓ (orbitSlot x i (orbitPoint hv))).1
  refine ⟨hF, ?_⟩
  by_cases hi : i.val < 2
  · obtain ⟨hI, hM⟩ := hIMass hz
    have hBound (p : Space3) : |f p| ≤ I p * (Cₒ * δ * ‖x‖) := by
      change |orbitPairs j hℓ p (orbitSlot x i (orbitPoint hv))| ≤ _
      rw [orbit_pair_slot_apply j hℓ p x i hv, ite_eq_left hi]
      change |orbitOuterSum j v z p * I p| ≤ _
      rw [abs_mul, abs_of_nonneg (hI₀ p), mul_comm (I p)]
      apply mul_le_mul_of_nonneg_right _ (hI₀ p)
      simpa only [z, δ, orbit_screen_norm, ← mul_assoc] using hOThin hA hVol hv hz hs p
    calc
      _ ≤ ∫ p, I p * (Cₒ * δ * ‖x‖) := integral_mono hF.abs (hI.mul_const _) hBound
      _ ≤ (Mᵢ * ‖x‖ ^ 2) * (Cₒ * δ * ‖x‖) := by
        rw [integral_mul_const]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [z, orbit_screen_norm] using hM
      _ = (Cₒ * Mᵢ) * (δ * ‖x‖ ^ 3) := by ring
      _ ≤ _ := by
        have hLe : Cₒ * Mᵢ ≤ Cₒ * Mᵢ + Cᵢ := le_add_of_nonneg_right hCᵢ
        have h := mul_le_mul_of_nonneg_right hLe (mul_nonneg hδ (pow_nonneg (norm_nonneg x) 3))
        simpa only [δ, ← mul_assoc] using h
  · have hO : Integrable O := orbit_outer_sum_integrable j hz hz
    have hBound (p : Space3) : |f p| ≤ O p * (Cᵢ * δ * ‖x‖) := by
      change |orbitPairs j hℓ p (orbitSlot x i (orbitPoint hv))| ≤ _
      rw [orbit_pair_slot_apply j hℓ p x i hv, ite_eq_right hi]
      change |O p * (∑ t : Index j, orbitInnerPair t ℓ v z p)| ≤ _
      rw [abs_mul, abs_of_nonneg (orbit_outer_sum_nonneg j z p)]
      apply mul_le_mul_of_nonneg_left _ (orbit_outer_sum_nonneg j z p)
      simpa only [z, δ, orbit_screen_norm, ← mul_assoc] using hIThin p hv hz hA hVol hs
    calc
      _ ≤ ∫ p, O p * (Cᵢ * δ * ‖x‖) := integral_mono hF.abs (hO.mul_const _) hBound
      _ ≤ ‖x‖ ^ 2 * (Cᵢ * δ * ‖x‖) := by
        rw [integral_mul_const]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [z, orbit_screen_norm] using orbit_outer_sum_mass_le j hz
      _ = Cᵢ * (δ * ‖x‖ ^ 3) := by ring
      _ ≤ _ := by
        have hLe : Cᵢ ≤ Cₒ * Mᵢ + Cᵢ := le_add_of_nonneg_left (mul_nonneg hCₒ hMᵢ)
        have h := mul_le_mul_of_nonneg_right hLe (mul_nonneg hδ (pow_nonneg (norm_nonneg x) 3))
        simpa only [δ, ← mul_assoc] using h

/-- Opening one of the four pair slots on a finite-volume momentum set
gives a square-root volume gain with the other six inputs fixed. -/
theorem orbit_anchor_thin_pair (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (x : E) (i : Fin 4) {v : Amp} (hv : Amplitude v) {A : Set Space3},
      MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      |orbitAnchorForm c j hℓ (orbitSlot x i (orbitPoint hv)) (fun _ => x)| ≤
        C * Real.sqrt (volume.real A) * normAmp v * ‖x‖ ^ 6 := by
  obtain ⟨B, hB, hPairs⟩ := orbit_thin_pairs_integral j hℓ
  obtain ⟨P, hP, hPlane⟩ := orbit_plane_triple_bound c
  obtain ⟨D, hD, hCost⟩ := orbit_plane_cost_bound
  refine ⟨B * P * D, by positivity, ?_⟩
  intro x i v hv A hA hVol hs
  let u := orbitSlot x i (orbitPoint hv)
  let X : Fin 3 → E := fun _ => x
  let K := P * D * ‖x‖ ^ 3
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hPnt (p : Space3) : |orbitPlanes c j hℓ p X| ≤ K := by
    have hCostX : orbitPlaneCost j X ≤ D * ‖x‖ ^ 3 := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, X] using hCost j X
    rw [orbit_planes_apply]
    exact (hPlane j hℓ p _ (fun _ => screen_valid x)).trans
      ((mul_le_mul_of_nonneg_left hCostX hP).trans_eq (by dsimp only [K]; ring))
  obtain ⟨hF, hFm⟩ := hPairs x i hv hA hVol hs
  have hDensity := ((orbit_mixed_integral c).choose_spec.2 j hℓ u X).1
  change |orbitAnchorForm c j hℓ u X| ≤ _
  rw [orbit_anchor_form_apply]
  calc
    _ ≤ ∫ p, |orbitMixedDensity c j hℓ u X p| := abs_integral_le_integral_abs
    _ ≤ ∫ p, |orbitPairs j hℓ p u| * K := by
      refine integral_mono hDensity.abs (hF.abs.mul_const _) fun p => ?_
      rw [orbitMixedDensity, abs_mul]
      exact mul_le_mul_of_nonneg_left (hPnt p) (abs_nonneg _)
    _ ≤ (B * Real.sqrt (volume.real A) * normAmp v * ‖x‖ ^ 3) * K := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right hFm hK
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Dynamics.Einstein
