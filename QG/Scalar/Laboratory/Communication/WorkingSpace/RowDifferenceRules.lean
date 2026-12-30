import QG.Scalar.Laboratory.Communication.WorkingSpace.RowDifference
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelIntegralPrice

/-! Composition and integration on the original spectral graph. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

variable {H : Hilbert} {E : Spectrum H} {U : Unitary H H} {n : ℕ}

theorem RowDifference.mono_const {C D : ℝ} {R Q : Op H}
    (h : RowDifference E U n C R Q) (hle : C ≤ D) : RowDifference E U n D R Q := by
  intro v b hv
  have hBound := h hv
  obtain ⟨w, _, hw⟩ := hv
  exact hBound.trans (mul_le_mul_of_nonneg_right hle ((norm_nonneg w).trans hw))

theorem RowDifference.mul {A B C₁ C₂ : ℝ} {R₁ R₂ Q₁ Q₂ : Op H}
    (hR₁ : ‖R₁‖ ≤ A) (hQ₂ : RowPrice E n n B Q₂)
    (h₁ : RowDifference E U n C₁ R₁ Q₁) (h₂ : RowDifference E U n C₂ R₂ Q₂) :
    RowDifference E U n (A * C₂ + C₁ * B) (R₁ * R₂) (Q₁ * Q₂) := by
  intro v b hv
  change ‖R₁ (R₂ (U v)) - U (Q₁ (Q₂ v))‖ ≤ _
  have hsplit : R₁ (R₂ (U v)) - U (Q₁ (Q₂ v)) =
      R₁ (R₂ (U v) - U (Q₂ v)) + (R₁ (U (Q₂ v)) - U (Q₁ (Q₂ v))) := by
    rw [map_sub]
    abel
  have hA : 0 ≤ A := (norm_nonneg _).trans hR₁
  rw [hsplit, add_mul, mul_assoc, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₁ (hQ₂ hv)))
  refine (R₁.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right hR₁ (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h₂ hv) hA)

/-- Integrate two rows with the same scalar coefficient and retain the
norm-weighted difference price. -/
theorem RowDifference.integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (k : Y → ℂ) (R Q : Y → Op H) (T S : Op H) (w : Y → ℝ)
    (hT : ∀ v, T v = ∫ t, k t • R t v ∂μ)
    (hS : ∀ v, S v = ∫ t, k t • Q t v ∂μ)
    (hIR : ∀ v, Integrable (fun t => k t • R t v) μ)
    (hIQ : ∀ v, Integrable (fun t => k t • Q t v) μ)
    (hMoment : Integrable (fun t => ‖k t‖ * w t) μ)
    (hRQ : ∀ᵐ t ∂μ, RowDifference E U n (w t) (R t) (Q t)) :
    RowDifference E U n (∫ t, ‖k t‖ * w t ∂μ) T S := by
  intro v b hv
  let L := unitaryOp U
  have hL (t : Y) : L (k t • Q t v) = k t • U (Q t v) := L.map_smul _ _
  have hUS : U (S v) = ∫ t, k t • U (Q t v) ∂μ := by
    change L (S v) = _
    rw [hS, ← L.integral_comp_comm (hIQ v)]
    simp only [hL]
  have hIU : Integrable (fun t => k t • U (Q t v)) μ := by
    simpa only [Function.comp_apply, hL] using L.integrable_comp (hIQ v)
  rw [hT, hUS, ← integral_sub (hIR (U v)) hIU, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae ((hIR (U v)).sub hIU).norm (hMoment.mul_const b) ?_)
  filter_upwards [hRQ] with t ht
  rw [← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht hv) (norm_nonneg _)

end QG.Scalar.Measurements.Laboratory
