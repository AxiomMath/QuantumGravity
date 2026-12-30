import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import QG.Boson.Boost.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Invariant one-leg measure, including its exact degree under dilation. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

def radialLegMeasure : Measure Space3 :=
  volume.withDensity fun k => ENNReal.ofReal (legMeasure k)

private theorem measurable_legWeight : Measurable (fun k => ENNReal.ofReal (legMeasure k)) := by
  unfold legMeasure
  fun_prop

private theorem legMeasure_nonneg' (k : Space3) : 0 ≤ legMeasure k := by
  unfold legMeasure
  positivity

theorem lintegral_radialLegMeasure_lorentz (A : Lorentz)
    {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k ∂radialLegMeasure) = ∫⁻ k, F (QG.Boson.momentumMap A k) ∂radialLegMeasure := by
  have hF' : Measurable (fun k => F (QG.Boson.momentumMap A k)) :=
    hF.comp (QG.Boson.continuous_momentumMap A).measurable
  rw [radialLegMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_legWeight hF,
    lintegral_withDensity_eq_lintegral_mul _ measurable_legWeight hF',
    QG.Boson.lintegral_momentum_substitution A]
  apply lintegral_congr_ae
  filter_upwards [QG.Boson.ae_momentum_ne_zero] with k hk
  let q := QG.Boson.momentumMap A k
  have hq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr (QG.Boson.momentum_ne_zero A hk)
  change ENNReal.ofReal (‖q‖ / ‖k‖) * (ENNReal.ofReal (legMeasure q) * F q) =
    ENNReal.ofReal (legMeasure k) * F q
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  unfold legMeasure
  have hπ := Real.pi_pos.ne'
  field_simp [hq, norm_ne_zero_iff.mpr hk, hπ]

theorem lintegral_radialLegMeasure_dilate {s : ℝ} (hs : 0 < s)
    {F : Space3 → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k ∂radialLegMeasure) = ENNReal.ofReal (s ^ 2) *
      ∫⁻ k, F (s • k) ∂radialLegMeasure := by
  have hmeas : Measurable ((s • ·) : Space3 → Space3) := measurable_const_smul _
  have h := Measure.map_addHaar_smul (volume : Measure Space3) hs.ne'
  rw [show Module.finrank ℝ Space3 = 3 by simp [Space3], abs_of_pos (inv_pos.mpr (pow_pos hs _))] at h
  have hle (k : Space3) : legMeasure (s • k) = s⁻¹ * legMeasure k := by
    unfold legMeasure
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    rw [show (2 * Real.pi)^3 * 2 * (s * ‖k‖) = s * ((2 * Real.pi)^3 * 2 * ‖k‖) by ring,
      mul_inv]
  have hF' : Measurable (fun k => F (s • k)) := hF.comp hmeas
  rw [radialLegMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_legWeight hF,
    lintegral_withDensity_eq_lintegral_mul _ measurable_legWeight hF']
  have hsub :
      (∫⁻ k, ENNReal.ofReal (legMeasure (s • k)) * F (s • k)) =
        ENNReal.ofReal ((s ^ 3)⁻¹) * ∫⁻ k, ENNReal.ofReal (legMeasure k) * F k := by
    change (∫⁻ k, ((fun k => ENNReal.ofReal (legMeasure k)) * F) (s • k)) = _
    rw [← lintegral_map (measurable_legWeight.mul hF) hmeas]
    rw [h, lintegral_smul_measure, smul_eq_mul]
    rfl
  simp_rw [hle, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), mul_assoc] at hsub
  change (∫⁻ k, ENNReal.ofReal s⁻¹ * ((fun k => ENNReal.ofReal (legMeasure k)) *
    (fun k => F (s • k))) k) = _ at hsub
  rw [lintegral_const_mul'' _ ((measurable_legWeight.mul hF').aemeasurable)] at hsub
  calc
    _ = (ENNReal.ofReal (s ^ 3) * ENNReal.ofReal ((s ^ 3)⁻¹)) *
        ∫⁻ k, ENNReal.ofReal (legMeasure k) * F k := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hs.le _), mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),
        ENNReal.ofReal_one, one_mul]
      rfl
    _ = _ := by rw [mul_assoc, ← hsub, ← mul_assoc,
                     ← ENNReal.ofReal_mul (pow_nonneg hs.le _)]
                congr 2
                field_simp

end QG.Scalar.Scattering
