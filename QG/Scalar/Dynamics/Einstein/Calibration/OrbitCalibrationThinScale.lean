import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift

/-! Exact rescaling of the support volume and the seven amplitude norms in a thin-slot bound. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private opening_interval_lift_volume from QG.Scalar.Dynamics.Einstein.Opening.OpeningIntervalLift
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem orbit_thin_scale {B : ℝ} (hB : 0 < B) {A : Set Space3} (hA : MeasurableSet A)
    (hV : volume A < ⊤) {v : Amp} (hv : Amplitude v) (hs : ∀ k ∉ A, v k = 0)
    (x : ↥screenSpace) :
    ∃ (w : Amp) (hw : Amplitude w) (D : Set Space3),
      MeasurableSet D ∧ volume D < ⊤ ∧ (∀ k ∉ D, w k = 0) ∧
      orbitPoint hw = Real.sqrt B • orbitDilate hB (orbitPoint hv) ∧
      (B⁻¹)^2 * (Real.sqrt (volume.real D) * normAmp w * ‖Real.sqrt B • orbitDilate hB x‖^6) =
        Real.sqrt (volume.real A) * normAmp v * ‖x‖^6 := by
  let D := (fun k : Space3 => B • k) ⁻¹' A
  let w := Real.sqrt B • dilate B v
  have hd := dilate_valid hB hv
  have hw : Amplitude w := line_valid hd _
  have hD : MeasurableSet D := hA.preimage (measurable_const_smul B)
  obtain ⟨hFin, hVol⟩ := opening_interval_lift_volume hB hA hV
  have hSupport (k : Space3) (hk : k ∉ D) : w k = 0 := by
    have hk' : B • k ∉ A := hk
    ext a
    simp [w, dilate, hs _ hk']
  have hPoint : orbitPoint hw = Real.sqrt B • orbitDilate hB (orbitPoint hv) := by
    rw [orbit_dilate_point hB hv]
    exact orbit_point_smul _ hd hw
  refine ⟨w, hw, D, hD, hFin, hSupport, hPoint, ?_⟩
  have hWNorm : normAmp w = Real.sqrt B * normAmp v := by
    dsimp only [w]
    rw [normAmp_real_smul _ hd, abs_of_nonneg (Real.sqrt_nonneg _), normAmp_dilate hB]
  have hCentre : ‖Real.sqrt B • orbitDilate hB x‖^6 = B^3 * ‖x‖^6 := by
    have hPow : (Real.sqrt B)^6 = B^3 := by
      rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, Real.sq_sqrt hB.le]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), (orbitDilate hB).norm_map,
      mul_pow, hPow]
  have hHalf : B^(-3/2 : ℝ) * Real.sqrt B = B⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hB,
      show (-3 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  change Real.sqrt (volume.real D) = B^(-3/2 : ℝ) * Real.sqrt (volume.real A) at hVol
  rw [hVol, hWNorm, hCentre]
  calc
    _ = (B⁻¹)^2 * ((B^(-3/2 : ℝ) * Real.sqrt B) * B^3) *
        (Real.sqrt (volume.real A) * normAmp v * ‖x‖^6) := by ring
    _ = _ := by
      rw [hHalf]
      field_simp

end QG.Scalar.Dynamics.Einstein
