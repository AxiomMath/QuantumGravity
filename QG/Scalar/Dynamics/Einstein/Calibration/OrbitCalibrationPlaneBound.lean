import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSupport
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPermutedCubicBound
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSignedCubic
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationFieldPlane

/-! The annular estimate for the cubic calibration form on its conserving plane. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration Canonical.BH.RegularFlow
open private frame_normAmp from QG.Boson.SpinForm
open private no_assignmentSupport_cubic_zero from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAssignmentSupport
open private calibrationRho_measurable calibrationStep_measurable calibrationRho_bound calibrationStep_bound
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSignedCubic

set_option autoImplicit false

private theorem anchorRadius_bounds {j : ℕ} (t : Index j)
    (ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings) :
    (2 : ℝ) ^ (-4 : ℤ) ≤ radius t ∧ 2 * radius t ≤ 2 := by
  have he := Finset.mem_Ico.mp ht
  have hRadius : radius t = (2 : ℝ) ^ responseCalibrationRingIndex t :=
    (responseCalibration_assignedRing t).2
  have hUpper : radius t ≤ 1 := by
    calc
      radius t = (2 : ℝ) ^ responseCalibrationRingIndex t := hRadius
      _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ = 1 := zpow_zero _
  refine ⟨?_, by linarith⟩
  rw [hRadius]
  exact zpow_le_zpow_right₀ (by norm_num) he.1

/-- The two anchored annuli give a stage-independent cubic bound, with
the square root of the remaining annulus radius. -/
theorem orbit_calibration_plane_bound (c : Constants) :
    ∃ C ≥ (0 : ℝ), ∀ (j : ℕ) (s : Fin 3 → Index j) (σ : Equiv.Perm (Fin 3)),
      (responseCalibrationRingIndex (s (σ 0)) ∈ responseCalibrationAnchorRings ∧
        responseCalibrationRingIndex (s (σ 1)) ∈ responseCalibrationAnchorRings ∧
        responseCalibrationRingIndex (s (σ 2)) ∈ responseCalibrationThirdRings j) →
      ∀ y : Fin 3 → Amp, (∀ i, Amplitude (y i)) →
        ‖((assignedMask s).term c).form (fun i => coordinates 0 (y i))‖ ≤
          C * Real.sqrt (radius (s (σ 2))) * ∏ i, normAmp (y i) := by
  obtain ⟨D, hD, hCubic⟩ := responseCalibration_cubicValue_bound_permuted c
    (L := (2 : ℝ) ^ (-4 : ℤ)) (H := 2) (by positivity) (by norm_num)
  let a : ℝ := 1 / (2 * Real.sqrt 2)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨a * (8 * D), mul_nonneg ha (mul_nonneg (by norm_num) hD), ?_⟩
  intro j s σ hRings y hy
  obtain ⟨h₀, h₀H⟩ := anchorRadius_bounds _ hRings.1
  obtain ⟨h₁, h₁H⟩ := anchorRadius_bounds _ hRings.2.1
  have h₂H : radius (s (σ 2)) ≤ 2 := by
    have he : responseCalibrationRingIndex (s (σ 2)) < 1 :=
      (Finset.mem_filter.mp hRings.2.2).2
    calc
      radius (s (σ 2)) = (2 : ℝ) ^ responseCalibrationRingIndex (s (σ 2)) :=
        (responseCalibration_assignedRing _).2
      _ ≤ (2 : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he.le
      _ = 2 := zpow_one _
  let F (i : Fin 3) := frameRep (shift (y i))
  have hF (i : Fin 3) : Amplitude (F i) := (frameRep_real (shift (y i))).1
  have hFNorm (i : Fin 3) : normAmp (F i) ≤ 2 * normAmp (y i) :=
    (frame_normAmp _).le.trans (shift_bound (hy i))
  have hProd : (∏ i, normAmp (F i)) ≤ ∏ i, 2 * normAmp (y i) :=
    Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hFNorm i)
  let V := responseCalibrationCubicValue c j (dyadicCut 0).rho step (radius ∘ s) (F 0) (F 1) (F 2)
  have hV : ‖V‖ ≤ D * Real.sqrt (radius (s (σ 2))) * ∏ i, normAmp (F i) := by
    simpa only [V, Function.comp_apply, Fin.prod_univ_three, mul_assoc] using
      (hCubic j (dyadicCut 0).rho step calibrationRho_measurable calibrationStep_measurable
        calibrationRho_bound calibrationStep_bound (radius ∘ s) σ h₀ h₀H h₁ h₁H
        (radius_pos _) h₂H (F 0) (F 1) (F 2) (hF 0) (hF 1) (hF 2)).2
  calc
    _ = a * |V.re| := by
      rw [assignedMask_term s c y hy]
      change ‖((a * V.re : ℝ) : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
    _ ≤ a * (D * Real.sqrt (radius (s (σ 2))) * ∏ i, normAmp (F i)) :=
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm V).trans hV) ha
    _ ≤ a * (D * Real.sqrt (radius (s (σ 2))) * ∏ i, 2 * normAmp (y i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hProd (mul_nonneg hD (Real.sqrt_nonneg _))) ha
    _ = _ := by simp only [Fin.prod_univ_three]; ring

/-- An assignment without support on the conserving plane gives the zero form
on amplitude inputs. -/
theorem orbit_calibration_plane_zero (c : Constants) {j : ℕ} (s : Fin 3 → Index j)
    (hs : ¬ responseCalibrationAssignmentSupported s) (y : Fin 3 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ((assignedMask s).term c).form (fun i => coordinates 0 (y i)) = 0 := by
  rw [assignedMask_term s c y hy, no_assignmentSupport_cubic_zero c s hs]
  simp

end QG.Scalar.Dynamics.Einstein
