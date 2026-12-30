import QG.Scalar.Measurements.Area.Synthesis.MeshGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-! Dimension-free exponential moments of independent centered Gaussian
squares, with the quadratic coefficient scale measured in the square sum. -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

private theorem centeredSquare_density (t x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (t * (x^2 - 1)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t)) * Real.exp (-(1 / 2 - t) * x^2) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

theorem gaussian_centeredSquare_exp_integrable {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * (x^2 - 1))) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
    centeredSquare_density]
  exact (integrable_exp_neg_mul_sq (sub_pos.mpr ht)).const_mul _

theorem gaussian_centeredSquare_exp_integral {t : ℝ} (ht : t < 1 / 2) :
    (∫ x : ℝ, Real.exp (t * (x^2 - 1)) ∂gaussianReal 0 1) =
      Real.exp (-t) / Real.sqrt (1 - 2*t) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, centeredSquare_density, integral_const_mul, integral_gaussian]
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht' : (0 : ℝ) < 1 / 2 - t := sub_pos.mpr ht
  have he : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
    have hn : 1 - 2 * t ≠ 0 := by linarith
    field_simp
  rw [he, Real.sqrt_div hpi.le]
  field_simp

/-- The exact centered-square transform has no term of first order in
its logarithm. The bound works with either sign of the coefficient. -/
theorem gaussian_centeredSquare_exp_bound {t : ℝ} (ht : |t| ≤ 1 / 4) :
    (∫ x : ℝ, Real.exp (t * (x^2 - 1)) ∂gaussianReal 0 1) ≤ Real.exp (4 * t^2) := by
  have ht' := abs_le.mp ht
  have hpos : 0 < 1 - 2*t := by linarith only [ht'.2]
  rw [gaussian_centeredSquare_exp_integral (by linarith only [ht'.2]), Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hpos, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hbound : (1 - 2 * t)⁻¹ - 1 = (2*t) / (1 - 2*t) := by field_simp; ring
  rw [hbound] at hlog
  calc
    _ ≤ -t + (2*t) / (1 - 2*t) * (1 / 2) := by linarith only [hlog]
    _ = (2*t^2) / (1 - 2*t) := by
      have hp : (1 - t * 2) ≠ 0 := by linarith
      field_simp [hpos.ne', hp]
      ring
    _ ≤ _ := (div_le_iff₀ hpos).mpr (by
      nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 4 - t by linarith only [ht'.2])])

theorem gaussian_diag_exp_bound {ι : Type*} [Fintype ι] (eigen : ι → ℝ) (t : ℝ)
    (ht : ∀ i, |t * eigen i| ≤ 1/4) :
    (∫ x : ι → ℝ, Real.exp (t * ∑ i, eigen i * (x i^2 - 1))
      ∂(Measure.pi (fun _ : ι => gaussianReal 0 1))) ≤
      Real.exp (4 * t^2 * ∑ i, eigen i^2) := by
  have hExp (x : ι → ℝ) : Real.exp (t * ∑ i, eigen i * (x i^2 - 1)) =
      ∏ i, Real.exp (t * eigen i * (x i^2 - 1)) := by
    rw [mul_sum, Real.exp_sum]
    simp_rw [mul_assoc]
  simp_rw [hExp]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Real.exp (t * eigen i * (x^2 - 1)))]
  calc
    _ ≤ ∏ i, Real.exp (4 * (t * eigen i)^2) := by
      apply Finset.prod_le_prod₀
      · intro i _
        exact integral_nonneg fun _ => (Real.exp_pos _).le
      · intro i _
        exact gaussian_centeredSquare_exp_bound (ht i)
    _ = _ := by
      rw [← Real.exp_sum, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring

end QG.Scalar.Measurements.Area.Synthesis
