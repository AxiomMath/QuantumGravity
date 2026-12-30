import QG.Scalar.Scattering.Transport.FieldDilationMeasure
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameEnergyLift

/-! Momentum and proper-frame coefficients are fixed along centred dilation. -/

noncomputable section

open Set QG.ScalarModel QG.Canonical.BindingRanges

namespace QG.Scalar.Scattering

open QG.Scalar.Binding

set_option autoImplicit false

private theorem fieldCentredDilation_shape {n : ℕ} (k : Shell n) {r : ℝ} (hr : 0 < r) :
    shape (fieldCentredDilation Finset.univ k r) = shape k := by
  have hsum : (∑ i, fieldCentredDilation Finset.univ k r i) = ∑ i, k i :=
    fieldCentredDilation_sum Finset.univ k r
  have hc : centred (fieldCentredDilation Finset.univ k r) = r • centred k := by
    funext i
    simp only [centred, hsum]
    simp only [fieldCentredDilation_apply, Finset.card_univ, Fintype.card_fin, Finset.mem_univ,
      ite_true, add_sub_cancel_left, Pi.smul_apply, centred]
  have hLen : (∑ i, ‖r • centred k i‖) = r * ∑ i, ‖centred k i‖ := by
    simp only [norm_smul, Real.norm_of_nonneg hr.le, Finset.mul_sum]
  funext i
  simp only [shape, hc, Pi.smul_apply, smul_smul]
  rw [hLen, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-- Positive centred dilation preserves both total momentum and the proper frame. -/
theorem vacancyFrameMomentum_dilation {m : ℕ} (c : Constants) (k : Shell (m + 2))
    {r : ℝ} (hr : 0 < r) :
    let z := vacancyFrameCoordinates c k
    let z' := vacancyFrameCoordinates c (fieldCentredDilation Finset.univ k r)
    (z'.1.2, z'.2) = (z.1.2, z.2) := by
  apply Prod.ext
  · exact congrArg (fun p : Space3 => c.length • p) (fieldCentredDilation_sum Finset.univ k r)
  · let k' := fieldCentredDilation Finset.univ k r
    change vacancyShellFrameMatrix k' = vacancyShellFrameMatrix k
    have hshape : shape k' = shape k := fieldCentredDilation_shape k hr
    have hmem : k' ∈ vacancyPhysicalFrameCarrier m ↔ k ∈ vacancyPhysicalFrameCarrier m := by
      change shape k' ∈ vacancyFrameCarrier m ↔ shape k ∈ vacancyFrameCarrier m
      rw [hshape]
    by_cases hk : k ∈ vacancyPhysicalFrameCarrier m
    · have hk' := hmem.mpr hk
      simp only [vacancyShellFrameMatrix, dite_eq_left hk', dite_eq_left hk]
      exact congrArg vacancyRotationFrameMatrix (Subtype.ext hshape)
    · have hk' : k' ∉ vacancyPhysicalFrameCarrier m := fun h => hk (hmem.mp h)
      simp only [vacancyShellFrameMatrix, dite_eq_right hk', dite_eq_right hk]

/-- Along positive centred dilation the physical strip wave factors pointwise
into its constant-coefficient wave and the original momentum-frame coefficient. -/
theorem vacancyFrameEnergyWave_dilation_factor {m : ℕ} (c : Constants) (I U : Set ℝ)
    (S : Set (Shell (m + 2))) (R : ℝ) (f : Space3 × VacancySO3 → ℂ)
    (k : Shell (m + 2)) {r : ℝ} (hr : 0 < r) :
    let z := vacancyFrameCoordinates c k
    let k' := fieldCentredDilation Finset.univ k r
    vacancyFrameWave c I S (vacancyFrameEnergyWave U R f) k' =
      vacancyFrameWave c I S (vacancyFrameEnergyWave U R (fun _ => 1)) k' * f (z.1.2, z.2) := by
  let k' := fieldCentredDilation Finset.univ k r
  change vacancyFrameWave c I S (vacancyFrameEnergyWave U R f) k' =
    vacancyFrameWave c I S (vacancyFrameEnergyWave U R (fun _ => 1)) k' *
      f ((vacancyFrameCoordinates c k).1.2, (vacancyFrameCoordinates c k).2)
  have hcoords : ((vacancyFrameCoordinates c k').1.2, (vacancyFrameCoordinates c k').2) =
      ((vacancyFrameCoordinates c k).1.2, (vacancyFrameCoordinates c k).2) :=
    vacancyFrameMomentum_dilation c k hr
  rw [← hcoords]
  by_cases hk : k' ∈ vacancyFrameStrip c I S
  · simp only [vacancyFrameWave, indicator_of_mem hk, Function.comp_apply, vacancyFrameNormalize]
    by_cases hz : vacancyFrameCoordinates c k' ∈ (U ×ˢ Metric.ball 0 R) ×ˢ (univ : Set VacancySO3)
    · simp only [vacancyFrameEnergyWave, indicator_of_mem hz, mul_one, mul_assoc]
    · simp only [vacancyFrameEnergyWave, indicator_of_notMem hz, mul_zero, zero_mul]
  · simp only [vacancyFrameWave, indicator_of_notMem hk, zero_mul]

end QG.Scalar.Scattering
