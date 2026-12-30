import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

/-! A lower bound for the odd angular Gram form on the solid-angle measure. -/

open MeasureTheory QG.ScalarModel
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private rotationDeriv rotationDeriv_adjoint rotationDeriv_smooth angularLaplace_eq_rotations
  solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private angularLaplace_smooth from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

private theorem stationAngularFactor_apply (f : Function3) (x : Space3) :
    QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly f x =
      QG.Scalar.Laboratory.angularLaplace (QG.Scalar.Laboratory.angularLaplace f) x - 2 * QG.Scalar.Laboratory.angularLaplace f x := by
  have hPoly : QG.Scalar.Laboratory.angularFactorPoly = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X := by
    unfold QG.Scalar.Laboratory.angularFactorPoly
    ring
  have hCoeff (k : ℕ) : QG.Scalar.Laboratory.angularFactorPoly.coeff k =
      (if k = 2 then 1 else 0) - (if k = 1 then 2 else 0) := by
    rw [hPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
  have hSupport : QG.Scalar.Laboratory.angularFactorPoly.support = {1, 2} := by
    ext k
    simp only [Polynomial.mem_support_iff, hCoeff, Finset.mem_insert, Finset.mem_singleton]
    by_cases h₁ : k = 1 <;> by_cases h₂ : k = 2 <;> simp_all
  rw [QG.Scalar.Laboratory.applyAngularPoly, hSupport, Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
    Finset.sum_singleton]
  change QG.Scalar.Laboratory.angularFactorPoly.coeff 1 * QG.Scalar.Laboratory.angularLaplace f x +
    QG.Scalar.Laboratory.angularFactorPoly.coeff 2 * QG.Scalar.Laboratory.angularLaplace (QG.Scalar.Laboratory.angularLaplace f) x = _
  norm_num [hCoeff]
  ring

private theorem stationAngularAxial_le {f : Function3} (hf : ContDiff ℝ 2 f) :
    (∫ n : Angle, (rotationDeriv 0 1 f n.val) ^ 2 ∂solid) ≤
      ∫ n : Angle, f n.val * QG.Scalar.Laboratory.angularLaplace f n.val ∂solid := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hInt (i j : Axis) : Integrable
      (fun n : Angle => f n.val * rotationDeriv i j (rotationDeriv i j f) n.val) solid :=
    solid_continuous_integrable
      (hf.continuous.mul (rotationDeriv_smooth (m := 0) (rotationDeriv_smooth (m := 1) hf i j)
        i j).continuous)
  have hAdj (i j : Axis) :
      (∫ n : Angle, f n.val * rotationDeriv i j (rotationDeriv i j f) n.val ∂solid) =
        -(∫ n : Angle, (rotationDeriv i j f n.val) ^ 2 ∂solid) := by
    simpa only [pow_two] using rotationDeriv_adjoint hf₁ (rotationDeriv_smooth (m := 1) hf i j) i j
  simp only [angularLaplace_eq_rotations hf, mul_neg, mul_add, integral_neg]
  have hAdd := integral_add ((hInt 0 1).add (hInt 0 2)) (hInt 1 2)
  simp only [Pi.add_apply] at hAdd
  rw [hAdd, integral_add (hInt 0 1) (hInt 0 2), hAdj 0 1, hAdj 0 2, hAdj 1 2]
  have h02 : 0 ≤ ∫ n : Angle, (rotationDeriv 0 2 f n.val) ^ 2 ∂solid :=
    integral_nonneg fun _ => sq_nonneg _
  have h12 : 0 ≤ ∫ n : Angle, (rotationDeriv 1 2 f n.val) ^ 2 ∂solid :=
    integral_nonneg fun _ => sq_nonneg _
  linarith only [h02, h12]

/-- Completing a square in the angular Laplacian bounds the odd Gram form
from below by the axial rotation energy and the solid-angle L² mass. -/
theorem stationAngularLower {f : Function3} (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) *
          (∫ n : Angle, (n.val 0 * partialD f 1 n.val - n.val 1 * partialD f 0 n.val) ^ 2 ∂solid)
      - t ^ 2 * (∫ n : Angle, (f n.val) ^ 2 ∂solid) ≤
      ∫ n : Angle, f n.val * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly f n.val ∂solid := by
  let g := QG.Scalar.Laboratory.angularLaplace f
  have hg : ContDiff ℝ ∞ g := angularLaplace_smooth hf
  have hG : Integrable (fun n : Angle => (g n.val) ^ 2) solid :=
    solid_continuous_integrable (hg.continuous.pow 2)
  have hF : Integrable (fun n : Angle => (f n.val) ^ 2) solid :=
    solid_continuous_integrable (hf.continuous.pow 2)
  have hPair : Integrable (fun n : Angle => f n.val * g n.val) solid :=
    solid_continuous_integrable (hf.continuous.mul hg.continuous)
  have hGram :
      (∫ n : Angle, f n.val * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly f n.val ∂solid) =
        (∫ n : Angle, (g n.val) ^ 2 ∂solid) - 2 * ∫ n : Angle, f n.val * g n.val ∂solid := by
    have hExpand (n : Angle) :
        f n.val * QG.Scalar.Laboratory.applyAngularPoly QG.Scalar.Laboratory.angularFactorPoly f n.val =
          f n.val * QG.Scalar.Laboratory.angularLaplace g n.val - 2 * (f n.val * g n.val) := by
      rw [stationAngularFactor_apply]
      dsimp only [g]
      ring
    have hInt : Integrable (fun n : Angle => f n.val * QG.Scalar.Laboratory.angularLaplace g n.val) solid :=
      solid_continuous_integrable (hf.continuous.mul (angularLaplace_smooth hg).continuous)
    simp only [hExpand]
    rw [integral_sub hInt (hPair.const_mul 2), integral_const_mul,
      QG.Scalar.Laboratory.angularLaplace_solid_adjoint (contDiff_infty.mp hf 2) (contDiff_infty.mp hg 2)]
    simp only [pow_two, g]
  have hExpand (n : Angle) : (g n.val - t * f n.val) ^ 2 =
      (g n.val) ^ 2 - (2 * t) * (f n.val * g n.val) + t ^ 2 * (f n.val) ^ 2 := by ring
  have hSquare : 0 ≤ ∫ n : Angle, (g n.val - t * f n.val) ^ 2 ∂solid :=
    integral_nonneg fun _ => sq_nonneg _
  simp only [hExpand] at hSquare
  have hAdd := integral_add (hG.sub (hPair.const_mul (2 * t))) (hF.const_mul (t ^ 2))
  simp only [Pi.sub_apply] at hAdd
  rw [hAdd, integral_sub hG (hPair.const_mul (2 * t)), integral_const_mul,
    integral_const_mul] at hSquare
  have hAxial :
      (∫ n : Angle, (n.val 0 * partialD f 1 n.val - n.val 1 * partialD f 0 n.val) ^ 2 ∂solid) ≤
        ∫ n : Angle, f n.val * g n.val ∂solid :=
    stationAngularAxial_le (contDiff_infty.mp hf 2)
  have hWeighted := mul_le_mul_of_nonneg_left hAxial
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr ht))
  rw [hGram]
  linarith only [hSquare, hWeighted]

end QG.Scalar.Measurements.Stations
