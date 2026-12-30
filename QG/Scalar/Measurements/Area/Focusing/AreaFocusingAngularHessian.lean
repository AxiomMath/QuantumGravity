import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCoordinateRotation

/-! Cartesian derivatives of the rotation generator and its projected Hessian. -/

noncomputable section

open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open QG.Scalar.Binding QG.Scalar.Records
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

private theorem partialD_coordinate (i j : Axis) :
    partialD (fun x : Space3 => x j) i = fun _ => (if i = j then 1 else 0) := by
  funext x
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (axis i) = _
  rw [ContinuousLinearMap.fderiv]
  by_cases h : i = j
  · subst j
    simp [axis]
  · simp [axis,h,Ne.symm h]

private def linearCoordinate (a : Axis → ℝ) : Function3 := fun x =>
  ∑ j : Axis, a j * x j

private theorem linearCoordinate_smooth (a : Axis → ℝ) (m : ℕ) :
    ContDiff ℝ m (linearCoordinate a) :=
  ContDiff.sum fun j _ => (contDiff_const : ContDiff ℝ m fun _ : Space3 => a j).mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private theorem partialD_linearCoordinate (a : Axis → ℝ) (i : Axis) :
    partialD (linearCoordinate a) i = fun _ => a i := by
  funext x
  change partialD (fun y : Space3 => ∑ j : Axis, a j * y j) i x = a i
  rw [partialD_sum Finset.univ (f := fun j (y : Space3) => a j * y j)
    (fun j _ => ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable x).const_mul (a j))]
  simp [partialD_scale,partialD_coordinate,mul_ite]

private theorem partialD_mul_smooth {f g : Function3}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Axis) :
    partialD (fun x => f x * g x) i =
      fun x => partialD f i x * g x + f x * partialD g i x := by
  funext x
  rw [partialD_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  ring

private theorem partialD_add_smooth_local {f g : Function3}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Axis) :
    partialD (fun x => f x + g x) i =
      fun x => partialD f i x + partialD g i x := by
  funext x
  change fderiv ℝ (f+g) x (axis i) = _
  rw [fderiv_add (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x),
    _root_.add_apply]
  rfl

private theorem angularDerivative_partial {f : Function3} (hf : ContDiff ℝ 2 f)
    (v : Space3) (i : Axis) :
    partialD (focusingAngularDerivative v f) i = fun x =>
      ∑ a : Axis, (crossMatrix v a i * partialD f a x +
        linearCoordinate (fun b => crossMatrix v a b) x * partialD (partialD f a) i x) := by
  funext x
  change partialD (fun y => ∑ a : Axis, linearCoordinate (fun b => crossMatrix v a b) y * partialD f a y) i x = _
  rw [partialD_sum Finset.univ
    (f := fun a y => linearCoordinate (fun b => crossMatrix v a b) y * partialD f a y)
    (fun a _ => ((linearCoordinate_smooth _ 1).mul (partialD_smooth (m := 1) hf a)).differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialD_mul_smooth (linearCoordinate_smooth _ 1) (partialD_smooth (m := 1) hf a),
    partialD_linearCoordinate]

private theorem focusingAngularDerivative_smooth {f : Function3} {m : ℕ}
    (hf : ContDiff ℝ (m+1 : ℕ) f) (v : Space3) :
    ContDiff ℝ m (focusingAngularDerivative v f) :=
  ContDiff.sum fun a _ => (linearCoordinate_smooth (crossMatrix v a) m).mul
    (partialD_smooth hf a)

private theorem focusingDirectionalDerivative_smooth {f : Function3} {m : ℕ}
    (hf : ContDiff ℝ (m+1 : ℕ) f) (v : Space3) :
    ContDiff ℝ m (focusingDirectionalDerivative v f) :=
  ContDiff.sum fun a _ => contDiff_const.mul (partialD_smooth hf a)

private theorem directionalHessian {f : Function3} (hf : ContDiff ℝ 3 f) (v x : Space3) :
    cartesianHessian (focusingDirectionalDerivative v f) x =
      ∑ a : Axis, v a • cartesianHessian (partialD f a) x := by
  have hd (a : Axis) := partialD_smooth (m := 2) hf a
  have h1 (i : Axis) : partialD (focusingDirectionalDerivative v f) i =
      fun y => ∑ a : Axis, v a * partialD (partialD f a) i y := by
    funext y
    change partialD (fun z => ∑ a : Axis, v a * partialD f a z) i y = _
    rw [partialD_sum Finset.univ (f := fun a z => v a * partialD f a z)
      (fun a _ => ((hd a).differentiable (by decide) y).const_mul (v a))]
    simp only [partialD_scale]
  ext i j
  simp only [cartesianHessian,Matrix.of_apply,h1]
  rw [partialD_sum Finset.univ (fun a _ => (((partialD_smooth (m := 1) (hd a) i)
      ).differentiable one_ne_zero x).const_mul (v a))]
  simp only [partialD_scale,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]

private theorem angularHessian {f : Function3} (hf : ContDiff ℝ 3 f) (v x : Space3) :
    cartesianHessian (focusingAngularDerivative v f) x =
      (∑ a : Axis, (crossMatrix v *ᵥ (fun i => x i)) a •
        cartesianHessian (partialD f a) x) +
      (crossMatrix v)ᵀ * cartesianHessian f x + cartesianHessian f x * crossMatrix v := by
  have hd (a : Axis) := partialD_smooth (m := 2) hf a
  have hs (a i : Axis) :
      ContDiff ℝ 1 (fun y => linearCoordinate (fun b => crossMatrix v a b) y * partialD (partialD f a) i y) :=
    (linearCoordinate_smooth _ 1).mul (partialD_smooth (m := 1) (hd a) i)
  ext i j
  simp only [cartesianHessian,Matrix.of_apply]
  rw [angularDerivative_partial (show ContDiff ℝ 2 f from hf.of_le (by decide))]
  have hd1 (a : Axis) : ContDiff ℝ 1 (partialD f a) := (hd a).of_le (by decide)
  rw [partialD_sum Finset.univ
    (f := fun a y => crossMatrix v a i * partialD f a y +
      linearCoordinate (fun b => crossMatrix v a b) y * partialD (partialD f a) i y)
    (fun a _ => ((contDiff_const.mul (hd1 a)).differentiable
      one_ne_zero x).add ((hs a i).differentiable one_ne_zero x))]
  have he (a : Axis) :
      partialD (fun y => crossMatrix v a i * partialD f a y +
        linearCoordinate (fun b => crossMatrix v a b) y * partialD (partialD f a) i y) j x =
      crossMatrix v a i * partialD (partialD f a) j x +
        (crossMatrix v a j * partialD (partialD f a) i x +
          linearCoordinate (fun b => crossMatrix v a b) x * partialD (partialD (partialD f a) i) j x) := by
    rw [partialD_add_smooth_local (contDiff_const.mul (hd1 a)) (hs a i),
      partialD_mul_smooth (linearCoordinate_smooth _ 1) (partialD_smooth (m := 1) (hd a) i),
      partialD_linearCoordinate,partialD_scale]
  simp only [he,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,Matrix.of_apply,
    Matrix.smul_apply,smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [congrFun (partialD_comm (hf.of_le (by decide)) a i) x]
  change _ = linearCoordinate (fun b => crossMatrix v a b) x * _ + _ + _
  ring

end QG.Scalar.Laboratory
