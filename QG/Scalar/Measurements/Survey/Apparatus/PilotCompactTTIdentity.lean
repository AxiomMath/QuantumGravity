import QG.Scalar.Measurements.Survey.Apparatus.PilotOddAngularIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! On the annulus the literal Cartesian AST equals the polynomial
symmetric, trace-free, divergence-free tensor. -/

noncomputable section

open Filter
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel
open private angular_0 angular_1 angular_2 from QG.Scalar.Measurements.Survey.Apparatus.PilotOddCartesian
open private TensorExpression TensorExpression.physical TensorExpression.eval axisSum angularCurl
  shiftedAngularLaplacian radialFlux compactTensorExpression unitRadial angularProjection
  grazingRadius_smooth from QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTensor

set_option autoImplicit false
set_option maxHeartbeats 3000000

private def radiusC (χ : ContDiffBump (0 : Space3)) (x : Space3) : ℂ :=
  (grazingRadius χ x : ℂ)

@[fun_prop] private theorem radiusC_smooth (χ : ContDiffBump (0 : Space3)) : ContDiff ℝ ∞ (radiusC χ) :=
  Complex.ofRealCLM.contDiff.comp (grazingRadius_smooth χ)

private theorem radiusC_D (χ : ContDiffBump (0 : Space3)) {x : Space3}
    (hx : χ.rOut < ‖x‖) (i : Axis) :
    grazingD i (radiusC χ) x = grazingCoordinate i x / radiusC χ x := by
  have hnx : 0 < ‖x‖ := χ.rOut_pos.trans hx
  have hs := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hnx.ne'))
  have hNorm : (fun y : Space3 => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rw [hNorm] at hs
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hs
  have hv : radiusC χ =ᶠ[𝓝 x] fun y => ((‖y‖ : ℝ) : ℂ) :=
    (grazingRadius_eventuallyEq_norm χ hx).fun_comp Complex.ofReal
  change HasFDerivAt (fun y : Space3 => (‖y‖ : ℂ)) _ x at hc
  rw [grazingD, hv.fderiv_eq, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, EuclideanSpace.inner_single_right, axis, one_mul,
    Real.sqrt_sq hnx.le, grazingCoordinate, radiusC, grazingRadius_eq_norm χ hx.le]
  simp only [Complex.ofRealCLM_apply, starRingEnd_apply, star_trivial, two_nsmul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hnx.ne']
  ring

private theorem angular_radiusC (χ : ContDiffBump (0 : Space3)) {x : Space3}
    (hx : χ.rOut < ‖x‖) (i : Axis) :
    grazingAngular i (radiusC χ) x = 0 := by
  fin_cases i <;> norm_num <;>
    simp only [angular_0, angular_1, angular_2, radiusC_D χ hx] <;> ring


private theorem eval_input (u : Space3 → ℂ) :
    TensorExpression.physical TensorExpression.input u = u := rfl

private theorem eval_add {n : ℕ} (e f : TensorExpression n) (u : Space3 → ℂ) (x : Space3) :
    TensorExpression.physical (TensorExpression.add e f) u x =
      TensorExpression.physical e u x + TensorExpression.physical f u x := rfl

private theorem eval_coeff {n : ℕ} (a : Space3 → ℝ) (ha : ContDiff ℝ ∞ a)
    (e : TensorExpression n) (u : Space3 → ℂ) (x : Space3) :
    TensorExpression.physical (TensorExpression.coefficient a ha e) u x =
      (a x : ℂ) * TensorExpression.physical e u x := rfl

private theorem eval_diff {n : ℕ} (i : Axis) (e : TensorExpression n) (u : Space3 → ℂ) :
    TensorExpression.physical (TensorExpression.differentiate i e) u =
      grazingD i (TensorExpression.physical e u) := rfl

private theorem eval_lift {n : ℕ} (e : TensorExpression n) (u : Space3 → ℂ) (x : Space3) :
    TensorExpression.physical (TensorExpression.lift e) u x = TensorExpression.physical e u x := by
  change ((1 : ℝ) : ℂ) * TensorExpression.physical e u x = _
  simp

private theorem eval_axisSum {n : ℕ} (e : Axis → TensorExpression n) (u : Space3 → ℂ) (x : Space3) :
    TensorExpression.physical (axisSum e) u x = ∑ i : Axis, TensorExpression.physical (e i) u x := by
  simp only [axisSum, eval_add, Fin.sum_univ_three]

private theorem eval_angular {m : ℕ} (e : TensorExpression m) (u : Space3 → ℂ) (i : Axis) :
    TensorExpression.physical (angularCurl i e) u = grazingAngular i (TensorExpression.physical e u) := by
  funext x
  simp only [angularCurl, grazingAngular, eval_axisSum, eval_coeff, eval_diff]

private theorem eval_shifted (u : Space3 → ℂ) :
    TensorExpression.physical (shiftedAngularLaplacian TensorExpression.input) u = grazingShiftedAngular u := by
  funext x
  simp only [shiftedAngularLaplacian, eval_add, eval_coeff, eval_axisSum, eval_lift, eval_input, eval_angular,
    grazingShiftedAngular, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, neg_mul, one_mul,
    sub_eq_add_neg]

private theorem eval_flux (χ : ContDiffBump (0 : Space3)) (u : Space3 → ℂ) :
    TensorExpression.physical (radialFlux χ TensorExpression.input) u =
      fun x => radiusC χ x * grazingEulerShift u x := by
  funext x
  simp only [radialFlux, eval_add, eval_coeff, eval_axisSum, eval_lift, eval_input, eval_diff,
    Complex.ofReal_mul, Complex.ofReal_ofNat, radiusC, grazingEulerShift,
    grazingEuler, grazingCoordinate, mul_add, Fin.sum_univ_three]
  ring

private theorem proj_row (X : Axis → ℂ) (s : ℂ) (i : Axis) (v : Axis → ℂ) :
    ∑ j : Axis, ((if i = j then 1 else 0) - s * X i * X j) * v j =
      v i - s * X i * (∑ j : Axis, X j * v j) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem proj_tensor (X : Axis → ℂ) (s : ℂ) (S : Axis → Axis → ℂ) (v : Axis → ℂ)
    (hS : ∀ a b, S a b = S b a) (hv : ∀ b, ∑ a : Axis, X a * S a b = v b)
    (hXv : ∑ a : Axis, X a * v a = 0) (i j : Axis) :
    ∑ a : Axis, ∑ b : Axis,
      ((if i = a then 1 else 0) - s * X i * X a) *
      ((if j = b then 1 else 0) - s * X j * X b) * S a b =
      S i j - s * (X i * v j + X j * v i) := by
  let P (i j : Axis) := (if i = j then 1 else 0) - s * X i * X j
  change (∑ a : Axis, ∑ b : Axis, P i a * P j b * S a b) = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hR (a : Axis) : (∑ b : Axis, P j b * S a b) = S a j - s * X j * v a := by
    rw [proj_row X s j (S a)]
    congr 1
    rw [← hv a]
    exact congrArg (fun t => s * X j * t) (Finset.sum_congr rfl fun b _ => by rw [hS a b])
  simp_rw [hR]
  rw [proj_row X s i (fun a => S a j - s * X j * v a)]
  have hRow : (∑ a : Axis, X a * (S a j - s * X j * v a)) = v j := by
    simp only [mul_sub, Finset.sum_sub_distrib, hv]
    have hs : (∑ a : Axis, X a * (s * X j * v a)) = s * X j * (∑ a : Axis, X a * v a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hs, hXv, mul_zero, sub_zero]
  rw [hRow]
  ring

private theorem proj_annulus (χ : ContDiffBump (0 : Space3)) {x : Space3} (hx : χ.rOut ≤ ‖x‖)
    (i j : Axis) :
    (angularProjection χ i j x : ℂ) = (if i = j then 1 else 0) -
      (grazingRadiusSquare x)⁻¹ * grazingCoordinate i x * grazingCoordinate j x := by
  have hr : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (χ.rOut_pos.trans_le hx).ne'
  simp only [angularProjection, unitRadial, grazingRadius_eq_norm χ hx, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, grazingRadiusSquare_eq_norm, Complex.ofReal_pow,
    grazingCoordinate]
  by_cases h : i = j <;> simp [h] <;> field_simp

private theorem proj_radial_zero (χ : ContDiffBump (0 : Space3)) {x : Space3}
    (hx : χ.rOut ≤ ‖x‖) (i : Axis) :
    ∑ a : Axis, (angularProjection χ i a x : ℂ) * grazingCoordinate a x = 0 := by
  have hQ : grazingRadiusSquare x ≠ 0 := by
    rw [grazingRadiusSquare_eq_norm]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (χ.rOut_pos.trans_le hx).ne')
  simp_rw [proj_annulus χ hx]
  rw [proj_row (fun j => grazingCoordinate j x) (grazingRadiusSquare x)⁻¹ i
    (fun j => grazingCoordinate j x)]
  change grazingCoordinate i x - (grazingRadiusSquare x)⁻¹ * grazingCoordinate i x *
    (∑ j : Axis, grazingCoordinate j x * grazingCoordinate j x) = _
  simp_rw [← pow_two]
  change grazingCoordinate i x - (grazingRadiusSquare x)⁻¹ * grazingCoordinate i x * grazingRadiusSquare x = _
  field_simp
  simp

private theorem eval_compact (χ : ContDiffBump (0 : Space3)) (u : Space3 → ℂ) (i j : Axis) (x : Space3) :
    grazingCartesianTensor χ i j u x = (radiusC χ x)⁻¹ *
      ((unitRadial χ x i : ℂ) * grazingAngular j (grazingShiftedAngular u) x +
        (unitRadial χ x j : ℂ) * grazingAngular i (grazingShiftedAngular u) x +
        ∑ a : Axis, ∑ b : Axis, (angularProjection χ i a x : ℂ) * (angularProjection χ j b x : ℂ) *
          (grazingD a (grazingAngular b (fun y => radiusC χ y * grazingEulerShift u y)) x +
            grazingD b (grazingAngular a (fun y => radiusC χ y * grazingEulerShift u y)) x)) := by
  simp only [grazingCartesianTensor, compactTensorExpression, eval_coeff, eval_add, eval_axisSum,
    eval_angular, eval_shifted, eval_diff, eval_flux, Complex.ofReal_inv, Complex.ofReal_mul, radiusC]


private theorem projectedGradient (B : Axis → Space3 → ℂ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hRadial : ∀ y, ∑ i : Axis, grazingCoordinate i y * B i y = 0)
    (χ : ContDiffBump (0 : Space3)) {x : Space3} (hx : χ.rOut < ‖x‖) (i j : Axis) :
    ∑ a : Axis, ∑ b : Axis, (angularProjection χ i a x : ℂ) * (angularProjection χ j b x : ℂ) *
      (grazingD a (B b) x + grazingD b (B a) x) =
      grazingD i (B j) x + grazingD j (B i) x -
        (grazingRadiusSquare x)⁻¹ * (grazingCoordinate i x * (grazingEuler (B j) x - B j x) +
          grazingCoordinate j x * (grazingEuler (B i) x - B i x)) := by
  have hD (k : Axis) (y : Space3) : (∑ a : Axis, grazingCoordinate a y * grazingD k (B a) y) = - B k y := by
    have hr : (fun y => ∑ a : Axis, grazingCoordinate a y * B a y) = fun _ => 0 := funext hRadial
    have hz := congrFun (congrArg (grazingD k) hr) y
    rw [grazingD_const, grazingD_sum _ _ _ (fun a _ => (grazingCoordinate_smooth a).mul (hB a))] at hz
    simp_rw [grazingD_mul _ (grazingCoordinate_smooth _) (hB _), grazingD_coordinate,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hDouble : (∑ a : Axis, grazingCoordinate a x * (grazingEuler (B a) x - B a x)) = 0 := by
    simp only [grazingEuler, mul_sub, Finset.sum_sub_distrib, hRadial, sub_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b : Axis, grazingCoordinate b x * (∑ a : Axis, grazingCoordinate a x * grazingD b (B a) x) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp_rw [hD, mul_neg, Finset.sum_neg_distrib, hRadial, neg_zero]
  refine (by
    simp_rw [proj_annulus χ hx.le]
    apply proj_tensor _ _ _ (fun a => grazingEuler (B a) x - B a x) _ _ hDouble
    · intro a b
      exact add_comm _ _
    · intro b
      simp only [mul_add, Finset.sum_add_distrib, grazingEuler, hD, sub_eq_add_neg])

theorem grazingCartesianTensor_eq_polynomial_on_annulus
    (χ : ContDiffBump (0 : Space3)) {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u)
    {x : Space3} (hx : χ.rOut < ‖x‖) (i j : Axis) :
    grazingCartesianTensor χ i j u x = grazingPolynomialTensor i j u x := by
  let B (k : Axis) := grazingAngular k (grazingEulerShift u)
  let R := radiusC χ
  have hR : R x ≠ 0 := by
    simpa only [R, radiusC, grazingRadius_eq_norm χ hx.le] using
      Complex.ofReal_ne_zero.mpr (χ.rOut_pos.trans hx).ne'
  have hQ : grazingRadiusSquare x = R x ^ 2 := by
    simp [R, radiusC, grazingRadiusSquare_eq_norm, grazingRadius_eq_norm χ hx.le]
  have hUnit (k : Axis) : (unitRadial χ x k : ℂ) = grazingCoordinate k x / R x := by
    simp [unitRadial, grazingCoordinate, R, radiusC]
  have hD (a b : Axis) :
      grazingD a (grazingAngular b (fun y => R y * grazingEulerShift u y)) x =
        R x * grazingD a (B b) x + (grazingCoordinate a x / R x) * B b x := by
    have he : grazingAngular b (fun y => R y * grazingEulerShift u y) =ᶠ[𝓝 x] fun y => R y * B b y := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      rw [grazingAngular_mul b (radiusC_smooth χ) (grazingEulerShift_smooth hu)]
      change R y * B b y + grazingEulerShift u y * grazingAngular b (radiusC χ) y = _
      rw [angular_radiusC χ hy, mul_zero, add_zero]
    rw [grazingD, he.fderiv_eq]
    change grazingD a (fun y => R y * B b y) x = _
    rw [grazingD_mul a (radiusC_smooth χ) (grazingAngular_smooth (grazingEulerShift_smooth hu) b),
      radiusC_D χ hx]
    ring
  have hTerm :
      (∑ a : Axis, ∑ b : Axis, (angularProjection χ i a x : ℂ) * (angularProjection χ j b x : ℂ) *
        (grazingD a (grazingAngular b (fun y => R y * grazingEulerShift u y)) x +
          grazingD b (grazingAngular a (fun y => R y * grazingEulerShift u y)) x)) =
        R x * (∑ a : Axis, ∑ b : Axis, (angularProjection χ i a x : ℂ) * (angularProjection χ j b x : ℂ) *
          (grazingD a (B b) x + grazingD b (B a) x)) := by
    let P (i j : Axis) := (angularProjection χ i j x : ℂ)
    let X (i : Axis) := grazingCoordinate i x
    have hz (k : Axis) : (∑ a : Axis, P k a * X a) = 0 := proj_radial_zero χ hx.le k
    simp_rw [hD]
    change (∑ a : Axis, ∑ b : Axis, P i a * P j b *
      (R x * grazingD a (B b) x + X a / R x * B b x +
        (R x * grazingD b (B a) x + X b / R x * B a x))) = _
    have h₁ : (∑ a : Axis, ∑ b : Axis, P i a * P j b * (X a / R x * B b x)) = 0 := by
      have hEq : (∑ a : Axis, ∑ b : Axis, P i a * P j b * (X a / R x * B b x)) =
          (∑ a : Axis, P i a * X a) * (∑ b : Axis, P j b * (B b x / R x)) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hEq, hz, zero_mul]
    have h₂ : (∑ a : Axis, ∑ b : Axis, P i a * P j b * (X b / R x * B a x)) = 0 := by
      have hEq : (∑ a : Axis, ∑ b : Axis, P i a * P j b * (X b / R x * B a x)) =
          (∑ a : Axis, P i a * (B a x / R x)) * (∑ b : Axis, P j b * X b) := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hEq, hz, mul_zero]
    calc
      _ = R x * (∑ a : Axis, ∑ b : Axis, P i a * P j b * (grazingD a (B b) x + grazingD b (B a) x)) +
          ((∑ a : Axis, ∑ b : Axis, P i a * P j b * (X a / R x * B b x)) +
            (∑ a : Axis, ∑ b : Axis, P i a * P j b * (X b / R x * B a x))) := by
        simp only [Fin.sum_univ_three]
        ring
      _ = _ := by rw [h₁, h₂, add_zero, add_zero]
  rw [eval_compact, hUnit i, hUnit j, hTerm,
    projectedGradient B (fun k => grazingAngular_smooth (grazingEulerShift_smooth hu) k)
      (grazingAngular_radial_zero _) χ hx, hQ]
  have ha (k : Axis) := grazingShiftedAngular_radial u hu k x
  rw [hQ] at ha
  rw [eq_sub_of_add_eq (ha j), eq_sub_of_add_eq (ha i)]
  unfold grazingPolynomialTensor
  change _ = grazingD i (B j) x + grazingD j (B i) x -
    (grazingCoordinate i x * grazingAngular j (grazingLaplace u) x +
      grazingCoordinate j x * grazingAngular i (grazingLaplace u) x)
  dsimp only [R, B]
  field_simp [show radiusC χ x ≠ 0 from hR]
  ring

end QG.Scalar.Laboratory.NativePilotAdmission
