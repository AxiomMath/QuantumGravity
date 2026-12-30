import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The two surviving translation profiles pay the integrated Hessian slot. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

variable {Y V : Type*} [MeasurableSpace Y] {μ : Measure Y}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A section with two surviving annular profiles has a Bochner integral
bound in their two Plancherel prices, on the original measure. The norm
in the output may be a finite rank nuclear norm. -/
theorem signedLocal_survivingPair_integral_le {f g : Y → ℝ} {K : Y → V} {C : ℝ}
    (hC : 0 ≤ C) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hK : AEStronglyMeasurable K μ)
    (hPrice : ∀ᵐ y ∂μ, ‖K y‖ ≤ C * (‖f y‖ * ‖g y‖)) :
    Integrable K μ ∧
      ‖∫ y, K y ∂μ‖ ≤ C * (Real.sqrt (∫ y, ‖f y‖ ^ (2 : ℕ) ∂μ) *
                          Real.sqrt (∫ y, ‖g y‖ ^ (2 : ℕ) ∂μ)) := by
  have hprod : Integrable (fun y => ‖f y‖ * ‖g y‖) μ := hf.norm.integrable_mul hg.norm
  have hI : Integrable K μ := (hprod.const_mul C).mono' hK hPrice
  refine ⟨hI, (norm_integral_le_integral_norm K).trans ?_⟩
  calc
    _ ≤ ∫ y, C * (‖f y‖ * ‖g y‖) ∂μ := integral_mono_ae hI.norm (hprod.const_mul C) hPrice
    _ = C * (∫ y, ‖f y‖ * ‖g y‖ ∂μ) := integral_const_mul C _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      have h2 : (2 : ℝ).HolderConjugate 2 := by
        rw [Real.holderConjugate_iff]
        norm_num
      have h := integral_mul_norm_le_Lp_mul_Lq h2
        (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
        (by simpa using hg : MemLp g (ENNReal.ofReal 2) μ)
      simpa only [Real.rpow_two, Real.sqrt_eq_rpow, one_div] using h

end QG.Scalar.Fields
