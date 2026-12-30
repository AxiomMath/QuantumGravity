import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingCentreCut
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.FlatMarkerMarginal
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalLocalizedFillingPrice

/-! The exact common normalization of the masked filling and marker. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.BH hiding plateau
open scoped InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalFillingMaskMass

open PhysicalFillingCentreCut (unitMask)
open PhysicalCopyTrueMarker (dilation referenceRadius referenceScale)
open FlatMarkerEnvelope (envelopeMass envelopeMass_scale envelopeMass_pos)
open PhysicalLocalizedFillingPrice (momentumBudget)
open QG.Scalar.Binding.PressureFillingSmoothCut (energyMomentumMask)
open private plateau plateau_eq_one from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingSmoothCut
theorem unitMask_radial (z : Space3) : unitMask z = (FlatMarkerEnvelope.plateau z : ℂ) := by
  have h0 : plateau 1 ((0 - 0 : ℝ) ^ 2) = 1 := by
    apply plateau_eq_one (by norm_num)
    norm_num
  rw [unitMask, energyMomentumMask, h0, one_mul]
  congr 1
  unfold plateau FlatMarkerEnvelope.plateau
  congr 1
  ring

private theorem angularMaskMass (c : Constants) {σ : ℝ} (hσ : 0 < σ) :
    (∫ z : Space3, ‖unitMask (σ⁻¹ • (c.length • z))‖ ^ 2) =
      (σ / c.length) ^ 3 * envelopeMass 1 := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hq : 0 < σ / c.length := div_pos hσ hc
  have hMul : σ⁻¹ * c.length = (σ / c.length)⁻¹ := by field_simp
  calc
    _ = envelopeMass (σ / c.length) := by
      unfold envelopeMass
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        dsimp only
        rw [smul_smul, hMul, unitMask_radial, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := envelopeMass_scale hq

/-- The marker plateau is exactly four times the width of the
momentum mask. The ordered product loses a common factor 1/64 in
squared norm, so restoration uses the constant multiplier 8. -/
theorem quarter_mask_mass (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ) :
    (∫ z : Space3, ‖unitMask ((momentumBudget q τ)⁻¹ • (c.length • z))‖ ^ 2) *
      (c.length ^ 3 / (dilation q ^ 3 * envelopeMass (referenceRadius q τ))) = 1 / 64 := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hd : 0 < dilation q := PhysicalCopyTrueMarker.dilation_pos hq
  have hρ : 0 < referenceRadius q τ := by
    unfold referenceRadius referenceScale
    positivity
  have hσ : 0 < momentumBudget q τ :=
    div_pos (mul_pos hd hρ) (by norm_num)
  have hm : 0 < envelopeMass 1 := FlatMarkerEnvelope.envelopeMass_one_pos
  rw [angularMaskMass c hσ, envelopeMass_scale hρ]
  unfold momentumBudget
  field_simp [hc.ne', hd.ne', hρ.ne', hm.ne']
  all_goals ring

theorem angular_plateau (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    (p : Space3) (hp : ‖p‖ ≤ dilation q * referenceRadius q τ / (2 * c.length)) :
    (∫ v : MarkerRelative,
      ‖FlatMarkerPhysical.coefficient c hq τ (oneDateMarkerChart.symm (p, v)) (fun _ => sc)‖ ^ 2) =
      c.length ^ 3 / (dilation q ^ 3 * FlatMarkerEnvelope.envelopeMass (referenceRadius q τ)) := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hP : ‖c.length • p‖ ≤ dilation q * referenceRadius q τ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    calc
      _ ≤ c.length * (dilation q * referenceRadius q τ / (2 * c.length)) :=
        mul_le_mul_of_nonneg_left hp hc.le
      _ = _ := by field_simp
  have h := FlatMarkerMarginal.coefficient_centre_plateau c hq τ hw (c.length • p) hP
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have e := congrArg (fun a : ℝ => c.length ^ 3 * a) h
  rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul, ← div_eq_mul_inv] at e

end QG.Scalar.Microscopic.PhysicalFillingMaskMass
