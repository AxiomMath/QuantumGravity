import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkSquare
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Scattering

open ScalarModel

/-- Decay of the four-slot square integral implies decay against every sequence
of test functions in the unit ball of the two-slot (L²) space. -/
theorem softMark_dual (f : ℕ → Shell 2 → Space3 → ℂ)
    (hi : ∀ j, Integrable (softMarkSquare (f j)) volume)
    (hl : Tendsto (fun j => ∫ k, softMarkSquare (f j) k) atTop (𝓝 0))
    (g : ℕ → Shell 2 → ℂ) (hg : ∀ j, MemLp (g j) 2 volume)
    (hb : ∀ j, (∫ q, ‖g j q‖ ^ 2) ≤ 1) :
    Tendsto (fun j => ∫ q, conj (g j q) * ∫ p, f j q p) atTop (𝓝 0) := by
  let F (j : ℕ) (q : Shell 2) := ∫ p, f j q p
  let E (j : ℕ) := ∫ q, ‖F j q‖ ^ 2
  have hSquare (j : ℕ) : Integrable (fun q => ‖F j q‖ ^ 2) volume ∧
      (∫ k, softMarkSquare (f j) k) = (E j : ℂ) :=
    softMark_square (hi j)
  have hEnergy : Tendsto E atTop (𝓝 0) := by
    apply tendsto_ofReal_iff.mp
    rw [Complex.ofReal_zero]
    exact hl.congr fun j => (hSquare j).2
  have hRoot : Tendsto (fun j => Real.sqrt (E j)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hEnergy.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRoot
  refine Eventually.of_forall fun j => ?_
  change ‖∫ q, conj (g j q) * F j q‖ ≤ Real.sqrt (E j)
  have hNormMeas : AEStronglyMeasurable (fun q => ‖F j q‖) volume := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm] using
      Real.continuous_sqrt.comp_aestronglyMeasurable (hSquare j).1.aestronglyMeasurable
  have hNorm : MemLp (fun q => ‖F j q‖) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hNormMeas).mpr
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hSquare j).1
  have hUnit : Real.sqrt (∫ q, ‖g j q‖ ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (hb j)).trans_eq Real.sqrt_one
  calc
    _ ≤ ∫ q, ‖conj (g j q) * F j q‖ := norm_integral_le_integral_norm _
    _ = ∫ q, ‖g j q‖ * ‖F j q‖ := by simp only [norm_mul, Complex.norm_conj]
    _ ≤ Real.sqrt (∫ q, ‖g j q‖ ^ 2) * Real.sqrt (E j) :=
      integral_mul_le_sqrt_integral_sq_mul (hg j).norm hNorm
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hUnit (Real.sqrt_nonneg (E j))

end QG.Scalar.Scattering
