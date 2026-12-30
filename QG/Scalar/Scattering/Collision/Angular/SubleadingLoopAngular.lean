import QG.Scalar.Scattering.Collision.Angular.SubleadingLoop
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The remaining tensor integral after azimuth averaging. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering

private def tensorAngularIntegrand (X z : ℝ) : ℝ :=
  (|z-X|^3 + (3/2) * (1-X*z) * ((1-X^2)*(1-z^2)) - (1-X*z)^3) / (1-z^2)

private def tensorAngularUpper (X z : ℝ) : ℝ :=
  (1+X)^2 / 2 * ((3 - (2-X)*z) - 2*(1+X)*(z+1)⁻¹)

private theorem tensorAngular_reflect (X z : ℝ) :
    tensorAngularIntegrand X z = tensorAngularIntegrand (-X) (-z) := by
  unfold tensorAngularIntegrand
  rw [show -z - -X = -(z-X) by ring, abs_neg]
  congr 1 <;> ring

private theorem tensorAngular_eq_upper {X : ℝ} (hX : -1 < X) :
    EqOn (tensorAngularIntegrand X) (tensorAngularUpper X) (Ioo X 1) := by
  intro z hz
  have hz₀ : -1 < z := hX.trans hz.1
  have hDen : 1-z^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0 < 1+z by linarith)]
  have hDen' : z+1 ≠ 0 := by linarith
  unfold tensorAngularIntegrand tensorAngularUpper
  rw [abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
  field_simp [hDen, hDen']
  ring

private theorem tensorAngular_upper_integrable {X : ℝ} (hX : X ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (tensorAngularIntegrand X) volume X 1 := by
  apply (intervalIntegrable_congr_uIoo
    (by simpa only [uIoo_of_le hX.2.le] using tensorAngular_eq_upper hX.1)).mpr
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hX.2.le]
  have hInv : ContinuousOn (fun z : ℝ => (z+1)⁻¹) (Icc X 1) :=
    (continuous_id.add continuous_const).continuousOn.inv₀ fun z hz => by
      change z+1 ≠ 0
      linarith [hz.1, hX.1]
  exact continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul hInv))

/-- The factor from polynomial division has only a linear term and
a translated reciprocal on the interval above the cut. -/
private theorem tensorAngular_upper_integral {X : ℝ} (hX : X ∈ Ioo (-1 : ℝ) 1) :
    (∫ z in X..1, tensorAngularIntegrand X z) =
      (1+X)^2/2 * (3*(1-X) - (2-X)*(1-X^2)/2 +
        2*(1+X)*Real.log ((1+X)/2)) := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hX.2.le (tensorAngular_eq_upper hX.1)]
  have hInvOn : ContinuousOn (fun z : ℝ => (z+1)⁻¹) (uIcc X 1) := by
    rw [uIcc_of_le hX.2.le]
    exact (continuous_id.add continuous_const).continuousOn.inv₀ fun z hz => by
      change z+1 ≠ 0
      linarith [hz.1, hX.1]
  have hPoly : IntervalIntegrable (fun z : ℝ => 3 - (2-X)*z) volume X 1 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hLog : (∫ z in X..1, (z+1)⁻¹) = -Real.log ((1+X)/2) := by
    rw [intervalIntegral.integral_comp_add_right (f := fun z : ℝ => z⁻¹) 1,
      integral_inv_of_pos (show 0 < X+1 by linarith [hX.1]) (by norm_num),
      ← Real.log_inv]
    congr 1
    field_simp
    ring
  have hLinear : IntervalIntegrable (fun z : ℝ => (2-X)*z) volume X 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  unfold tensorAngularUpper
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hPoly (hInvOn.intervalIntegrable.const_mul _),
    intervalIntegral.integral_sub (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ => (3 : ℝ)) volume X 1)
      hLinear,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_id, hLog, smul_eq_mul]
  ring

/-- The one-dimensional residual tensor integral, with the two polynomial
angular moments included. -/
theorem subleadingTensorSquare_angular {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let X := 1-2*r
    (∫ z in (-1 : ℝ)..1,
      (|z-X|^3 + (3/2)*(1-X*z)*((1-X^2)*(1-z^2)) - (1-X*z)^3) / (1-z^2)) / 2 +
      (1/15 - 7*r*(1-r)/5) = subleadingTensorSquare r := by
  let X := 1-2*r
  change (∫ z in (-1 : ℝ)..1, tensorAngularIntegrand X z) / 2 +
    (1/15 - 7*r*(1-r)/5) = subleadingTensorSquare r
  have hX : X ∈ Ioo (-1 : ℝ) 1 := ⟨by dsimp [X]; linarith [hr.2], by dsimp [X]; linarith [hr.1]⟩
  have hNegX : -X ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hX.2], by linarith [hX.1]⟩
  have hReflection : tensorAngularIntegrand X = fun z => tensorAngularIntegrand (-X) (-z) :=
    funext (tensorAngular_reflect X)
  have hLower : IntervalIntegrable (tensorAngularIntegrand X) volume (-1) X := by
    rw [hReflection, IntervalIntegrable.iff_comp_neg]
    simpa only [neg_neg] using (tensorAngular_upper_integrable hNegX).symm
  have hLowerEq : (∫ z in (-1 : ℝ)..X, tensorAngularIntegrand X z) =
      ∫ z in (-X)..1, tensorAngularIntegrand (-X) z := by
    calc
      _ = ∫ z in (-1 : ℝ)..X, tensorAngularIntegrand (-X) (-z) := by rw [hReflection]
      _ = _ := by rw [intervalIntegral.integral_comp_neg, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals hLower
    (tensorAngular_upper_integrable hX), hLowerEq,
    tensorAngular_upper_integral hNegX, tensorAngular_upper_integral hX]
  have hY : (1+X)/2 = 1-r := by dsimp [X]; ring
  have hR : (1+(-X))/2 = r := by dsimp [X]; ring
  rw [hY, hR, subleadingTensorSquare]
  dsimp [X]
  ring

end QG.Scalar.Scattering
