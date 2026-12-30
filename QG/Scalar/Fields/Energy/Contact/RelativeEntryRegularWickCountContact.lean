import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountOccupation

/-! Translation Plancherel and the count-inserted contact pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

/-- A translated annihilator row on the physical Lebesgue fibre. The
momentum test may be any bounded square-integrable representative. -/
theorem relativeEntry_countContact_bessel {f u : Space3 → ℂ}
    (hf : MemLp f 2 volume) (hu : MemLp u 2 volume) {M : ℝ}
    (hSup : ∀ᵐ k ∂volume, ‖f k‖ ≤ M) :
    let a := regularRemovedFourier (fun k => conj (f k) * u k)
    MemLp a 2 volume ∧
      (∫ y, ‖a y‖^2) ≤ (2 * Real.pi)^3 * M^2 * (∫ k, ‖u k‖^2) := by
  let w : Space3 → ℂ := fun k => conj (f k) * u k
  have hw₁ : Integrable w := hf.star.integrable_mul hu
  have hw₂ : MemLp w 2 volume := by
    refine (hu.norm.const_mul M).mono' (hf.star.aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_
    filter_upwards [hSup] with k hk
    simpa only [w, norm_mul, Complex.norm_conj] using mul_le_mul_of_nonneg_right hk (norm_nonneg (u k))
  obtain ⟨ha, hPa⟩ := regularRemovedFourier_plancherel hw₁ hw₂
  refine ⟨ha, ?_⟩
  rw [hPa, mul_assoc]
  conv_rhs => rw [← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae (hw₂.integrable_norm_pow (by decide))
    ((hu.integrable_norm_pow (by decide)).const_mul (M^2))
  filter_upwards [hSup] with k hk
  simpa only [w, norm_mul, Complex.norm_conj, mul_pow] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk 2) (sq_nonneg ‖u k‖)

/-- Contact integration keeps the two outer annihilator rows in their
original order and the remaining capped ladder in the middle. The
constant is the product of the physical translation square bounds. -/
theorem relativeEntry_countContact_pairing {H : Hilbert} {μ : Measure Space3}
    {l r : Space3 → H.E} {P : Space3 → Op H} {C : ℝ} (hC : 0 ≤ C)
    (hl : MemLp l 2 μ) (hr : MemLp r 2 μ) (hP : ∀ᵐ b ∂μ, ‖P b‖ ≤ C)
    (hm : AEStronglyMeasurable (fun b => P b (r b)) μ) :
    Integrable (fun b => ⟪l b, P b (r b)⟫_ℂ) μ ∧
      ‖∫ b, ⟪l b, P b (r b)⟫_ℂ ∂μ‖ ≤
        C * Real.sqrt (∫ b, ‖l b‖^2 ∂μ) * Real.sqrt (∫ b, ‖r b‖^2 ∂μ) := by
  have hpoint : ∀ᵐ b ∂μ, ‖⟪l b, P b (r b)⟫_ℂ‖ ≤ C * (‖l b‖ * ‖r b‖) := by
    filter_upwards [hP] with b hb
    calc
      _ ≤ ‖l b‖ * ‖P b (r b)‖ := norm_inner_le_norm _ _
      _ ≤ ‖l b‖ * (C * ‖r b‖) := mul_le_mul_of_nonneg_left
        (((P b).le_opNorm (r b)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hdom := (hl.norm.integrable_mul hr.norm).const_mul C
  have hpair := hdom.mono' (hl.aestronglyMeasurable.inner hm) hpoint
  refine ⟨hpair, (norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ b, C * (‖l b‖ * ‖r b‖) ∂μ := integral_mono_ae hpair.norm hdom hpoint
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (regularIntegralMul_le_sqrt hl.norm hr.norm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) hC

end QG.Scalar.Fields
