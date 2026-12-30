import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinWave
import QG.Scalar.Geometry.Flow.WordNorm

/-! Thin-input estimates for the open cubic plane slot. -/

noncomputable section

open MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private orbit_local_wave_ordinary from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationThinWave

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

private theorem thin_plane_coordinate_bound {y : Amp} (hy : Amplitude y) :
    ‖coordinates 0 y‖ ≤ normAmp y := by
  rw [← xNorm_zero_eq_normAmp]
  exact coordinates_norm_le_xNorm (trialAmplitude_x_zero hy)

/-- With one input supported on a finite measurable momentum set, the
localized plane triple gains the square root of its Lebesgue volume.
The constant is uniform in the position and in the choice of slot. -/
theorem orbit_calibration_thin_plane_triple (c : Constants) (j : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C ≥ (0 : ℝ), ∀ (p : Space3) (i : Fin 3) {v z : Amp}, Amplitude v → Amplitude z →
      ∀ {A : Set Space3}, MeasurableSet A → volume A < ⊤ → (∀ k ∉ A, v k = 0) →
      |orbitPlaneTriple c j ℓ p (Function.update (fun _ => z) i v)| ≤
        C * Real.sqrt (volume.real A) * normAmp v * normAmp z^2 := by
  obtain ⟨C, hC, hThin⟩ := orbit_calibration_thin_wave j hℓ
  let N (s : Fin 3 → Index j) := ‖((assignedMask s).term c).form‖
  let C₁ := ∑ s : Fin 3 → Index j, N s
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C₁ * C, mul_nonneg hC₁ hC, ?_⟩
  intro p i v z hv hz A hA hVol hs
  let X := Function.update (fun _ : Fin 3 => z) i v
  let δ := C * Real.sqrt (volume.real A) * normAmp v
  let U := Function.update (fun _ : Fin 3 => normAmp z) i δ
  let W (s : Fin 3 → Index j) (t : Fin 3) := orbitLocalWave (s t) ℓ (X t) p
  have hX (t : Fin 3) : Amplitude (X t) := by
    by_cases ht : t = i
    · subst t
      simpa only [X, Function.update_self] using hv
    · simpa only [X, Function.update_of_ne ht] using hz
  have hValid (s : Fin 3 → Index j) (t : Fin 3) : Amplitude (W s t) :=
    (orbit_local_wave_ordinary (s t) hℓ p (hX t)).1
  have hNorm (s : Fin 3 → Index j) (t : Fin 3) : ‖coordinates 0 (W s t)‖ ≤ U t := by
    refine (thin_plane_coordinate_bound (hValid s t)).trans ?_
    by_cases ht : t = i
    · subst t
      simpa only [W, U, X, Function.update_self] using (hThin (s i) p hv hA hVol hs).1
    · simpa only [W, U, X, Function.update_of_ne ht] using
        (orbit_local_wave_ordinary (s t) hℓ p hz).2
  have hProduct : (∏ t : Fin 3, U t) = δ * normAmp z^2 := by
    rw [Fin.prod_univ_three]
    fin_cases i <;> norm_num [U, Function.update] <;> ring
  have hBound (s : Fin 3 → Index j) :
      |(((assignedMask s).term c).form (fun t => coordinates 0 (W s t))).re| ≤
        N s * (δ * normAmp z^2) := by
    have hProd : (∏ t, ‖coordinates 0 (W s t)‖) ≤ δ * normAmp z^2 :=
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun t _ => hNorm s t)).trans_eq hProduct
    exact ((Complex.abs_re_le_norm _).trans
      (((assignedMask s).term c).form.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_left hProd (norm_nonneg _))
  change |∑ s : Fin 3 → Index j, (((assignedMask s).term c).form
    (fun t => coordinates 0 (W s t))).re| ≤ _
  calc
    _ ≤ ∑ s : Fin 3 → Index j, |(((assignedMask s).term c).form
      (fun t => coordinates 0 (W s t))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s : Fin 3 → Index j, N s * (δ * normAmp z^2) := Finset.sum_le_sum fun s _ => hBound s
    _ = _ := by rw [← Finset.sum_mul]; change C₁ * (δ * normAmp z^2) = _; dsimp only [δ]; ring

end QG.Scalar.Dynamics.Einstein
