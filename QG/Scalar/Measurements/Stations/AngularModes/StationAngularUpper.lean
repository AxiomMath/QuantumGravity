import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
import QG.Scalar.Measurements.Stations.AngularModes.StationOddMoment

/-! A differential upper bound for each monomial moment of an odd angular potential. -/

open MeasureTheory QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private angularLaplace_iterate_smooth angularLaplace_iterate_coefficient
  from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

set_option autoImplicit false

private theorem stationAngular_square_hasSum {f : Function3} (hf : ContDiff ℝ ∞ f) :
    HasSum (fun i : QG.Scalar.Laboratory.SolidHarmonicIndex => (QG.Scalar.Laboratory.solidCoefficient f i)^2)
      (∫ n : Angle, (f n.val)^2 ∂solid) := by
  have hSupport : (1 : Polynomial ℝ).support = {0} := by
    simpa only [Polynomial.C_1] using Polynomial.support_C (one_ne_zero : (1 : ℝ) ≠ 0)
  have hOne (x : Space3) : QG.Scalar.Laboratory.applyAngularPoly 1 f x = f x := by
    simp only [QG.Scalar.Laboratory.applyAngularPoly, hSupport, Finset.sum_singleton, Polynomial.coeff_one_zero,
      one_mul, Function.iterate_zero_apply]
  simpa only [Polynomial.eval_one, one_mul, hOne, pow_two] using
    QG.Scalar.Laboratory.solidAngularPoly_hasSum 1 hf.continuous hf

/-- Each odd monomial moment is bounded by the squared potential and its
corresponding angular Laplacian iterate with reciprocal weights. -/
theorem stationAngularUpper {f : Function3} (hf : ContDiff ℝ ∞ f) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    stationOddMoment (Polynomial.X^r) f ≤
      t * (∫ n : Angle, (f n.val)^2 ∂solid) +
      t⁻¹ * (∫ n : Angle, (((QG.Scalar.Laboratory.angularLaplace^[r+2]) f) n.val)^2 ∂solid) := by
  let g := (QG.Scalar.Laboratory.angularLaplace^[r+2]) f
  have hg : ContDiff ℝ ∞ g := angularLaplace_iterate_smooth hf (r+2)
  have hMoment := QG.Scalar.Laboratory.solidAngularPoly_hasSum (Polynomial.X^r * QG.Scalar.Laboratory.angularFactorPoly) hf.continuous hf
  have hBound :=
    ((stationAngular_square_hasSum hf).mul_left t).add ((stationAngular_square_hasSum hg).mul_left t⁻¹)
  unfold stationOddMoment
  rw [← hMoment.tsum_eq, ← hBound.tsum_eq]
  refine hMoment.summable.tsum_le_tsum ?_ hBound.summable
  intro i
  let a := (i.1 : ℝ) * (i.1 + 1)
  have hA : 0 ≤ a := by dsimp only [a]; positivity
  have hPower : a^r * a * (a-2) ≤ a^(r+2) := by
    rw [pow_succ a (r+1), pow_succ a r]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num))
      (mul_nonneg (pow_nonneg hA _) hA)
  have hWeight : a^(r+2) ≤ t + t⁻¹*(a^(r+2))^2 := by
    field_simp [ht.ne', ht]
    nlinarith only [sq_nonneg (a^(r+2) - t), sq_nonneg (a^(r+2)), sq_nonneg t]
  change QG.Scalar.Laboratory.solidCoefficient f i * ((Polynomial.X^r * QG.Scalar.Laboratory.angularFactorPoly).eval a *
    QG.Scalar.Laboratory.solidCoefficient f i) ≤ t * (QG.Scalar.Laboratory.solidCoefficient f i)^2 + t⁻¹ * (QG.Scalar.Laboratory.solidCoefficient g i)^2
  have hCoeff : QG.Scalar.Laboratory.solidCoefficient g i = a^(r+2) * QG.Scalar.Laboratory.solidCoefficient f i :=
    angularLaplace_iterate_coefficient hf i (r+2)
  rw [hCoeff]
  simp only [QG.Scalar.Laboratory.angularFactorPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_C]
  calc
    _ = (a^r * a * (a-2)) * (QG.Scalar.Laboratory.solidCoefficient f i)^2 := by ring
    _ ≤ (t + t⁻¹*(a^(r+2))^2) * (QG.Scalar.Laboratory.solidCoefficient f i)^2 :=
      mul_le_mul_of_nonneg_right (hPower.trans hWeight) (sq_nonneg _)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
