import QG.Geometry.Constraints.RotationAlgebra

/-! Differentiation and the metric and momentum fields under spatial similarities. -/

noncomputable section

open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

theorem vector_diff {V : Vector3} (hV : ∀ i, Differentiable ℝ (V i)) (x : Space3) :
    (Matrix.of fun i j => partialD ((T.vector V) i) j x) =
      T.length⁻¹ • T.mat (Matrix.of fun i j => partialD (V i) j (T.point x)) := by
  have hp : Differentiable ℝ T.point := T.linear.differentiable.add (differentiable_const _)
  ext i j
  have hterm (a : Axis) : DifferentiableAt ℝ (fun y => T.R i a * (V a ∘ T.point) y) x :=
    ((hV a).comp hp).differentiableAt.const_mul _
  have hpartial (a : Axis) := T.partial_pull (hV a (T.point x)) j
  change partialD (fun y => ∑ a, T.R i a * (V a ∘ T.point) y) j x = _
  rw [partialD_sum Finset.univ (fun a _ => hterm a)]
  simp only [partialD_scale, hpartial, Matrix.smul_apply, smul_eq_mul, mat, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, vec, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hess_pull {f : Function3} (hf : ContDiff ℝ 2 f) (x : Space3) :
    (Matrix.of fun i j => partialD (partialD (f ∘ T.point) j) i x) =
      T.length⁻¹ ^ 2 • T.mat (Matrix.of fun i j => partialD (partialD f j) i (T.point x)) := by
  have hgrad : partialD (f ∘ T.point) =
      fun i y => T.length⁻¹ * T.vector (partialD f) i y := by
    funext i y
    exact T.partial_pull (hf.differentiable (by decide) (T.point y)) i
  have hdiff (i : Axis) : Differentiable ℝ (partialD f i) :=
    (partialD_smooth (m := 1) hf i).differentiable one_ne_zero
  calc
    _ = T.length⁻¹ • (Matrix.of fun i j => partialD ((T.vector (partialD f)) i) j x)ᵀ := by
      ext i j
      simp only [hgrad, Matrix.of_apply, partialD_scale, Matrix.smul_apply, smul_eq_mul,
        Matrix.transpose_apply]
    _ = _ := by
      rw [T.vector_diff hdiff, Matrix.transpose_smul, T.mat_transpose, smul_smul, ← pow_two]
      rfl

theorem grad2_pull {f : Function3} (hf : ContDiff ℝ 2 f) (x : Space3) :
    grad2 (f ∘ T.point) x = T.length⁻¹ ^ 2 * grad2 f (T.point x) := by
  have h := congrArg Matrix.trace (T.hess_pull hf x)
  simp only [Matrix.trace_smul, T.mat_trace, smul_eq_mul] at h
  simpa only [grad2, Matrix.trace, Matrix.diag_apply, Matrix.of_apply] using h

theorem data_metric (z : Fields) (c : Constants) (p : Potentials) :
    (T.data z).metric c (T.potentials p) = T.metric (z.metric c p) := by
  have hmetric (z : Fields) (p : Potentials) (y : Space3) :
      z.metric c p y = (1 + p.u y) • (1 : Mat3) + c.kappa • Matrix.of (fun i j => z.q i j y) := by
    ext i j
    simp only [Fields.metric, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, kr]
  funext x
  change (T.data z).metric c (T.potentials p) x = T.mat (z.metric c p (T.point x))
  rw [hmetric, hmetric, T.mat_add, T.mat_smul, T.mat_smul, T.mat_one]
  rfl

theorem data_momentum (z : Fields) (c : Constants) (p : Potentials)
    (hY : ∀ i, Differentiable ℝ (p.Y i)) :
    (T.data z).momentum c (T.potentials p) = T.length⁻¹ • T.metric (z.momentum c p) := by
  let D (V : Vector3) (y : Space3) : Mat3 := Matrix.of fun i j => partialD (V i) j y
  let P (z : Fields) (y : Space3) : Mat3 := Matrix.of fun i j => z.p i j y
  have hmomentum (z : Fields) (p : Potentials) (y : Space3) :
      z.momentum c p y = c.kappa⁻¹ • P z y + (D p.Y y)ᵀ + D p.Y y -
        ((2 / 3 : ℝ) * (D p.Y y).trace) • (1 : Mat3) := by
    ext i j
    simp only [Fields.momentum, P, D, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.one_apply, kr, div_eq_mul_inv]
    ring
  funext x
  have hP : P (T.data z) x = T.length⁻¹ • T.mat (P z (T.point x)) := rfl
  have hD : D (T.potentials p).Y x = T.length⁻¹ • T.mat (D p.Y (T.point x)) := T.vector_diff hY x
  change (T.data z).momentum c (T.potentials p) x = T.length⁻¹ • T.mat (z.momentum c p (T.point x))
  rw [hmomentum, hmomentum, hP, hD]
  simp only [T.mat_sub, T.mat_add, T.mat_smul, T.mat_one, ← T.mat_transpose,
    Matrix.transpose_smul, Matrix.trace_smul, T.mat_trace, smul_eq_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end QG.Geometry.SpatialSimilarity
