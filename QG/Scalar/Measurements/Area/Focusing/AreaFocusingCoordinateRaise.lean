import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinatePolynomials
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateRotation
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity

/-! The projected Hessian of the harmonic part of a coordinate product. -/

noncomputable section

open Matrix MvPolynomial QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers

namespace QG.Scalar.Laboratory

open private pderiv_radiusSquared from QG.Scalar.Measurements.Area.Focusing.FischerDecomposition
open private angularPolynomial from QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinatePolynomials
open private polynomialHessian tensorProjectionLinear ttproject_one_on_angle from QG.Scalar.Measurements.Area.Focusing.AreaFocusingConstantParity
open private normal_dot_normal project_as_rank_one trace_project_product
  from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

private theorem polynomialHessian_mul (P Q : CartesianPolynomial) (n : Space3) :
    polynomialHessian n (P*Q) =
      polynomialFunction P n • polynomialHessian n Q +
      polynomialFunction Q n • polynomialHessian n P +
      vecMulVec (fun i => partialD (polynomialFunction P) i n)
        (fun i => partialD (polynomialFunction Q) i n) +
      vecMulVec (fun i => partialD (polynomialFunction Q) i n)
        (fun i => partialD (polynomialFunction P) i n) := by
  ext i j
  simp [polynomialHessian,cartesianHessian,partialD_polynomialFunction,
    polynomialFunction,vecMulVec_apply]
  ring

private theorem polynomialHessian_X (i : Axis) (n : Space3) :
    polynomialHessian n (MvPolynomial.X i) = 0 := by
  ext a b
  simp only [polynomialHessian,LinearMap.coe_mk,AddHom.coe_mk,cartesianHessian,
    Matrix.of_apply,partialD_polynomialFunction,Matrix.zero_apply]
  by_cases h : a = i
  · subst a
    simp
  · simp [pderiv_X_of_ne (Ne.symm h)]

private theorem polynomialGradient_X (i a : Axis) (n : Space3) :
    partialD (polynomialFunction (MvPolynomial.X i)) a n = axis i a := by
  rw [partialD_polynomialFunction]
  by_cases h : i = a
  · subst a
    simp [axis,polynomialFunction]
  · simp [pderiv_X_of_ne h,axis,polynomialFunction,h]

private theorem polynomialGradient_radius (a : Axis) (n : Space3) :
    partialD (polynomialFunction radiusSquared) a n = 2 * n a := by
  rw [partialD_polynomialFunction,pderiv_radiusSquared]
  simp [polynomialFunction]

private theorem polynomialHessian_radius (n : Space3) :
    polynomialHessian n radiusSquared = (2 : ℝ) • (1 : Mat3) := by
  ext i j
  simp only [polynomialHessian,LinearMap.coe_mk,AddHom.coe_mk,cartesianHessian,
    Matrix.of_apply,partialD_polynomialFunction,pderiv_radiusSquared,pderiv_C_mul]
  change polynomialFunction (C 2 * pderiv j (MvPolynomial.X i)) n =
    (2 : ℝ) * (1 : Mat3) i j
  by_cases h : i = j
  · subst j
    simp [polynomialFunction]
  · simp [pderiv_X_of_ne h, polynomialFunction,h]

private theorem ttproject_eq_zero_of_screen (n : Space3) (hn : ‖n‖ = 1)
    (A : Mat3) (hA : Project n * A * Project n = 0) : TTproject n A = 0 := by
  have ht : (Project n * A).trace = 0 := by
    rw [← trace_project_product n hn A,hA,Matrix.trace_zero]
  simp [TTproject,hA,ht]

private theorem ttproject_normalRank (n : Space3) (hn : ‖n‖ = 1) (w : Axis → ℝ) :
    TTproject n (vecMulVec (fun i => n i) w) = 0 ∧
      TTproject n (vecMulVec w (fun i => n i)) = 0 := by
  have hLeft : Project n *ᵥ (fun i => n i) = 0 := by
    rw [project_as_rank_one n hn,Matrix.sub_mulVec,Matrix.one_mulVec,vecMulVec_mulVec,
      normal_dot_normal n hn]
    simp
  have hRight : (fun i => n i) ᵥ* Project n = 0 := by
    rw [project_as_rank_one n hn,Matrix.vecMul_sub,Matrix.vecMul_one,vecMul_vecMulVec,
      normal_dot_normal n hn]
    simp
  constructor
  · apply ttproject_eq_zero_of_screen n hn
    rw [mul_vecMulVec,hLeft]
    simp only [show vecMulVec (0 : Axis → ℝ) w = 0 by ext i j; simp [vecMulVec_apply],zero_mul]

  · apply ttproject_eq_zero_of_screen n hn
    rw [mul_assoc,vecMulVec_mul,hRight]
    simp only [show vecMulVec w (0 : Axis → ℝ) = 0 by ext i j; simp [vecMulVec_apply],mul_zero]

private theorem sphereHess_radius_mul (Q : CartesianPolynomial) (n : Angle) :
    sphereHess (polynomialFunction (radiusSquared * Q)) n.val =
      sphereHess (polynomialFunction Q) n.val := by
  let t := tensorProjectionLinear n.val
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hr : polynomialFunction radiusSquared n.val = 1 := by
    simp only [polynomialFunction,radiusSquared,map_sum,map_pow,eval_X]
    rw [← EuclideanSpace.real_norm_sq_eq,hn,one_pow]
  have hvt : t (vecMulVec (fun i => 2 * n.val i)
      (fun i => partialD (polynomialFunction Q) i n.val)) = 0 := by
    change t (vecMulVec ((2 : ℝ) • (fun i => n.val i))
      (fun i => partialD (polynomialFunction Q) i n.val)) = 0
    rw [smul_vecMulVec,map_smul,show t (vecMulVec (fun i => n.val i) _) = 0 from
      (ttproject_normalRank _ hn _).1,smul_zero]
  have htv : t (vecMulVec (fun i => partialD (polynomialFunction Q) i n.val)
      (fun i => 2 * n.val i)) = 0 := by
    change t (vecMulVec (fun i => partialD (polynomialFunction Q) i n.val)
      ((2 : ℝ) • (fun i => n.val i))) = 0
    rw [vecMulVec_smul,map_smul,show t (vecMulVec _ (fun i => n.val i)) = 0 from
      (ttproject_normalRank _ hn _).2,smul_zero]
  have hOne : t 1 = 0 := ttproject_one_on_angle n
  change t (polynomialHessian n.val (radiusSquared * Q)) = t (polynomialHessian n.val Q)
  rw [polynomialHessian_mul,hr,one_smul,polynomialHessian_radius]
  simp only [polynomialGradient_radius,map_add,map_smul,hvt,htv,hOne,smul_zero,add_zero]

theorem focusingHarmonicCoordinateDerivative_eq {l : ℕ} (P : HarmonicPolynomial l) (i : Axis) :
    harmonicFunction (harmonicCoordinateDerivative P i) = partialD (harmonicFunction P) i := by
  exact (partialD_polynomialFunction P.val.val i).symm

theorem focusingHarmonicAngularDerivative_eq {l : ℕ} (hl : 1 ≤ l)
    (v : Space3) (P : HarmonicPolynomial l) :
    harmonicFunction (harmonicAngularDerivative hl v P) =
      focusingAngularDerivative v (harmonicFunction P) := by
  funext x
  change polynomialFunction (angularPolynomial v P.val.val) x = _
  simp [angularPolynomial,polynomialFunction,focusingAngularDerivative,harmonicFunction,
    partialD_polynomialFunction, Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem focusingHarmonicCoordinateRaise_screen {l : ℕ} (hl : 1 ≤ l)
    (P : HarmonicPolynomial l) (i : Axis) (n : Angle) :
    sphereHess (harmonicFunction (harmonicCoordinateRaise hl P i)) n.val =
      n.val i • sphereHess (harmonicFunction P) n.val +
        TTproject n.val
          (vecMulVec (fun a => axis i a) (fun a => partialD (harmonicFunction P) a n.val) +
           vecMulVec (fun a => partialD (harmonicFunction P) a n.val) (fun a => axis i a)) -
        (2 * (l : ℝ) + 1)⁻¹ • sphereHess (harmonicFunction (harmonicCoordinateDerivative P i)) n.val := by
  let t := tensorProjectionLinear n.val
  let h := polynomialHessian n.val
  let Q := (harmonicCoordinateDerivative P i).val.val
  let c : ℝ := (2 * (l : ℝ) + 1)⁻¹
  have hRad : t (h (radiusSquared * Q)) = t (h Q) := sphereHess_radius_mul Q n
  have hC : C c * (radiusSquared * Q) = c • (radiusSquared * Q) := by
    rw [MvPolynomial.smul_eq_C_mul]
  change t (h (MvPolynomial.X i * P.val.val - C c * (radiusSquared * Q))) =
    n.val i • t (h P.val.val) +
      t (vecMulVec (fun a => axis i a) (fun a => partialD (harmonicFunction P) a n.val) +
        vecMulVec (fun a => partialD (harmonicFunction P) a n.val) (fun a => axis i a)) -
      c • t (h Q)
  rw [hC,map_sub,map_smul,map_sub,map_smul,hRad]
  congr 1
  change t (polynomialHessian n.val (MvPolynomial.X i * P.val.val)) = _
  rw [polynomialHessian_mul,polynomialHessian_X]
  simp only [polynomialGradient_X,smul_zero,add_zero,map_add,map_smul]
  simp only [polynomialFunction,eval_X,add_assoc]
  rfl

end QG.Scalar.Laboratory
