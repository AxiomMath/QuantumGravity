import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Two deterministic energy derivatives of a contracted spatial summand. -/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Fields

open private tracePairProduct tracePairIntegral tracePair_integral_eq
  tracePairProduct_bound tracePairIntegral_bound from QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceProduct

variable {Y E : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tracePairProduct_norm : ‖tracePairProduct μ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact opNorm_le_bound _ (norm_nonneg _) (tracePairProduct_bound μ f)

private theorem tracePairIntegral_norm : ‖tracePairIntegral μ‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  exact opNorm_le_bound _ (norm_nonneg _) (tracePairIntegral_bound μ f)

private theorem norm_iteratedFDeriv_two_linear {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E →L[ℝ] V) (z : E) :
    ‖iteratedFDeriv ℝ 2 f z‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have h : fderiv ℝ f = fun _ => f := funext fun w => f.fderiv
  rw [h]
  simp

/-- The second deterministic differential of the spatial integral costs the
same two Lebesgue L² profiles and the three L∞ coefficient prices. -/
theorem registeredTrace_pairIntegral_second (f g : E →L[ℝ] Lp ℝ 2 μ)
    (c : E → Lp ℝ ⊤ μ) (hc : ContDiff ℝ 2 c) (z : E) :
    let I (w : E) := ∫ y, f w y * g w y * c w y ∂μ
    ContDiff ℝ 2 I ∧
      ‖iteratedFDeriv ℝ 2 I z‖ ≤ ‖f‖ * ‖g‖ *
        (2 * ‖c z‖ + 4 * ‖z‖ * ‖fderiv ℝ c z‖ + ‖z‖ ^ 2 * ‖iteratedFDeriv ℝ 2 c z‖) := by
  intro I
  let P := tracePairProduct μ
  let B := tracePairIntegral μ
  let q (w : E) := P (f w) (g w)
  have hQ : ContDiff ℝ 2 q := (P.contDiff.comp f.contDiff).clm_apply g.contDiff
  have hI : I = fun w => B (q w) (c w) :=
    funext fun w => (tracePair_integral_eq μ (f w) (g w) (c w)).symm
  rw [hI]
  refine ⟨(B.contDiff.comp hQ).clm_apply hc, ?_⟩
  have h₀ : ‖q z‖ ≤ ‖f‖ * ‖g‖ * ‖z‖ ^ 2 := by
    calc
      _ ≤ ‖f z‖ * ‖g z‖ := tracePairProduct_bound μ _ _
      _ ≤ (‖f‖ * ‖z‖) * (‖g‖ * ‖z‖) :=
        mul_le_mul (f.le_opNorm _) (g.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h₁ : ‖fderiv ℝ q z‖ ≤ 2 * ‖f‖ * ‖g‖ * ‖z‖ := by
    have h := P.norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (n := 1) (f.contDiff (n := 2)) (g.contDiff (n := 2)) z (by decide) (tracePairProduct_norm μ)
    norm_num [q, Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
      f.fderiv, g.fderiv] at h
    calc
      _ ≤ ‖f z‖ * ‖g‖ + ‖f‖ * ‖g z‖ := by
        simpa [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, g.fderiv] using h
      _ ≤ (‖f‖ * ‖z‖) * ‖g‖ + ‖f‖ * (‖g‖ * ‖z‖) := by
        exact add_le_add (mul_le_mul_of_nonneg_right (f.le_opNorm _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (g.le_opNorm _) (norm_nonneg _))
      _ = _ := by ring
  have h₂ : ‖iteratedFDeriv ℝ 2 q z‖ ≤ 2 * ‖f‖ * ‖g‖ := by
    have h := P.norm_iteratedFDeriv_le_of_bilinear_of_le_one
      (n := 2) (f.contDiff (n := 2)) (g.contDiff (n := 2)) z le_rfl (tracePairProduct_norm μ)
    simpa [q, Finset.sum_range_succ, norm_iteratedFDeriv_one, f.fderiv, g.fderiv,
      norm_iteratedFDeriv_two_linear] using h
  have h := B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hQ hc z
    (n := 2) le_rfl (tracePairIntegral_norm μ)
  norm_num [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h
  calc
    _ ≤ ‖q z‖ * ‖iteratedFDeriv ℝ 2 c z‖ + 2 * ‖fderiv ℝ q z‖ * ‖fderiv ℝ c z‖ +
        ‖iteratedFDeriv ℝ 2 q z‖ * ‖c z‖ := by
      simpa [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] using h
    _ ≤ (‖f‖ * ‖g‖ * ‖z‖ ^ 2) * ‖iteratedFDeriv ℝ 2 c z‖ +
        2 * (2 * ‖f‖ * ‖g‖ * ‖z‖) * ‖fderiv ℝ c z‖ +
        (2 * ‖f‖ * ‖g‖) * ‖c z‖ := by
      gcongr
    _ = _ := by ring

end QG.Scalar.Fields
