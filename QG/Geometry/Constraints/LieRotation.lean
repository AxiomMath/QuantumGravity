import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.ConnectionRotation
import QG.Geometry.Constraints.GaugeExpression

/-! The metric Lie derivative and the trace of the momentum Lie derivative under similarities. -/

noncomputable section

open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

private def advection (h : Metric3) (V : Vector3) (x : Space3) : Mat3 :=
  ∑ k, V k x • matD h k x

private theorem advection_apply (h : Metric3) (V : Vector3) (x : Space3) (i j : Axis) :
    advection h V x i j = ∑ k, V k x * entryD h k i j x := by
  simp only [advection, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matD_apply, entryD]

private theorem advection_metric {h : Metric3} (hh : MatSmooth 1 h) (V : Vector3) (x : Space3) :
    advection (T.metric h) (T.vector V) x = T.length⁻¹ • T.mat (advection h V (T.point x)) := by
  have hsum : T.mat (advection h V (T.point x)) =
      ∑ a, V a (T.point x) • T.mat (matD h a (T.point x)) := by
    simp only [advection, mat, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext i j
  rw [advection_apply, hsum]
  simp only [T.entry_metric hh, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  let v (a : Axis) := V a (T.point x)
  let m (a : Axis) := T.mat (matD h a (T.point x)) i j
  change (∑ k, T.vec v k * (T.length⁻¹ * T.vec m k)) = T.length⁻¹ * ∑ a, v a * m a
  calc
    _ = T.length⁻¹ * dotProduct (T.vec v) (T.vec m) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := congrArg (T.length⁻¹ * ·) (T.vec_dot v m)

private theorem advection_smul (r : ℝ) (h : Metric3) (V : Vector3) (x : Space3) :
    advection (r • h) V x = r • advection h V x := by
  ext i j
  simp only [advection_apply, entryD, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    partialD_scale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def velocityDeriv (V : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => partialD (V i) j x

private theorem lie_metric_eq (h : Metric3) (V : Vector3) (x : Space3) :
    (Matrix.of fun i j => lieMetric h V i j x) =
      advection h V x + (velocityDeriv V x)ᵀ * h x + h x * velocityDeriv V x := by
  ext i j
  simp only [lieMetric, Matrix.of_apply, Matrix.add_apply, advection_apply, Matrix.mul_apply,
    Matrix.transpose_apply, velocityDeriv, Finset.sum_add_distrib, mul_comm]

theorem lie_metric {h : Metric3} {V : Vector3} (hh : MatSmooth 1 h)
    (hV : ∀ i, Differentiable ℝ (V i)) (x : Space3) :
    (Matrix.of fun i j => lieMetric (T.metric h) (T.vector V) i j x) =
      T.length⁻¹ • T.mat (Matrix.of fun i j => lieMetric h V i j (T.point x)) := by
  have hD : velocityDeriv (T.vector V) x = T.length⁻¹ • T.mat (velocityDeriv V (T.point x)) :=
    T.vector_diff hV x
  rw [lie_metric_eq, lie_metric_eq, T.advection_metric hh, hD]
  simp only [metric, Matrix.transpose_smul, T.mat_transpose, Matrix.smul_mul, Matrix.mul_smul,
    ← T.mat_mul, ← smul_add, ← T.mat_add]

private theorem lie_momentum_trace_eq (P : Metric3) (V : Vector3) (x : Space3) :
    (∑ i, lieMomentum P V i x) =
      (advection P V x + (velocityDeriv V x).trace • P x -
        velocityDeriv V x * P x - P x * (velocityDeriv V x)ᵀ).trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lieMomentum, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply, advection_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, velocityDeriv, Matrix.of_apply,
    Matrix.trace, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_eq_mul]
  rw [Finset.sum_mul]
  simp only [mul_comm]

theorem lie_momentum_trace {P : Metric3} {V : Vector3} (hP : MatSmooth 1 P)
    (hV : ∀ i, Differentiable ℝ (V i)) (x : Space3) :
    (∑ i, lieMomentum (T.length⁻¹ • T.metric P) (T.vector V) i x) =
      T.length⁻¹ ^ 2 * ∑ i, lieMomentum P V i (T.point x) := by
  have hD : velocityDeriv (T.vector V) x = T.length⁻¹ • T.mat (velocityDeriv V (T.point x)) :=
    T.vector_diff hV x
  rw [lie_momentum_trace_eq, lie_momentum_trace_eq, advection_smul, T.advection_metric hP, hD]
  simp only [Pi.smul_apply, metric, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    T.mat_trace, Matrix.transpose_smul, T.mat_transpose, Matrix.smul_mul, Matrix.mul_smul,
    ← T.mat_mul, smul_eq_mul]
  ring

end QG.Geometry.SpatialSimilarity
