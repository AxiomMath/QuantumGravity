import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinPlane
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDiagonal
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPolynomial

/-! A finite-volume support bound in one cubic slot of the anchor integral. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- With one plane input supported on a finite measurable momentum set,
the anchor form gains the square root of its volume. -/
theorem orbit_anchor_thin_plane (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (x : ↥screenSpace) (i : Fin 3) {v : Amp} (hv : Amplitude v)
      {A : Set Space3}, MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      |orbitAnchorForm c j hℓ (fun _ => x) (orbitSlot x i (orbitPoint hv))| ≤
        C * Real.sqrt (volume.real A) * normAmp v * ‖x‖^6 := by
  obtain ⟨C, hC, hThin⟩ := orbit_calibration_thin_plane_triple c j hℓ
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro x i v hv A hA hVol hs
  let z := orbitSlot x i (orbitPoint hv)
  let w := Function.update (fun _ : Fin 3 => frameRep x) i v
  let K := C * Real.sqrt (volume.real A) * normAmp v * ‖x‖^2
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hRep (t : Fin 3) : frameRep (z t) =ᵐ[volume] w t := by
    by_cases ht : t = i
    · subst t
      simpa only [z, w, orbitSlot, Function.update_self] using orbit_point_rep hv
    · simp only [z, w, orbitSlot, Function.update_of_ne ht]
      exact Filter.EventuallyEq.rfl
  have hPlane (p : Space3) : |orbitPlanes c j hℓ p z| ≤ K := by
    have hEq : orbitPlanes c j hℓ p z = orbitPlaneTriple c j ℓ p w := by
      rw [orbit_planes_apply]
      unfold orbitPlaneTriple
      exact Finset.sum_congr rfl fun s _ => orbit_plane_form_congr_ae c s ℓ hRep p
    rw [hEq]
    simpa only [w, K, orbit_screen_norm] using hThin p i hv (screen_valid x) hA hVol hs
  obtain ⟨hI, hPair⟩ := orbit_pairs_bound j hℓ (fun _ => x)
  have hWeight : orbitPairWeight j x x ≤ ‖x‖^2 := by
    rw [pow_two]
    exact (orbit_pair_weight_le j x x).trans (mul_le_mul
      (orbit_taper_norm_le _ _ _) (orbit_taper_norm_le _ _ _)
      (orbit_taper_norm_nonneg _ _ _) (norm_nonneg _))
  have hMass : (∫ p, |orbitPairs j hℓ p (fun _ => x)|) ≤ 2 * ‖x‖^4 := by
    refine hPair.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hWeight (by norm_num)) hWeight
      (orbit_pair_weight_nonneg _ _ _) (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq ?_)
    ring
  have hDensity (p : Space3) : |orbitMixedDensity c j hℓ (fun _ => x) z p| ≤
      |orbitPairs j hℓ p (fun _ => x)| * K := by
    rw [orbitMixedDensity, abs_mul]
    exact mul_le_mul_of_nonneg_left (hPlane p) (abs_nonneg _)
  change |orbitAnchorForm c j hℓ (fun _ => x) z| ≤ _
  rw [orbit_anchor_form_apply]
  calc
    _ ≤ ∫ p, |orbitPairs j hℓ p (fun _ => x)| * K := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hI.abs.mul_const K)
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hDensity p)
    _ = (∫ p, |orbitPairs j hℓ p (fun _ => x)|) * K := integral_mul_const _ _
    _ ≤ (2 * ‖x‖^4) * K := mul_le_mul_of_nonneg_right hMass hK
    _ = _ := by dsimp only [K]; ring

end QG.Scalar.Dynamics.Einstein
