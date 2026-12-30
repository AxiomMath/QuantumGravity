import QG.Geometry.Constraints.ConnectionRotation
import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.GaugeExpression

/-! Covariance of the scalar Hessian and the traced lapse operator. -/

noncomputable section
open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

private theorem connection_gradient_rotation (Γ : Axis → Axis → Axis → ℝ)
    (v : Axis → ℝ) (i j : Axis) :
    (∑ a, T.conn Γ a i j * T.vec v a) =
      T.mat (Matrix.of fun k l => ∑ a, Γ a k l * v a) i j := by
  let w : Axis → ℝ := fun a => T.mat (Matrix.of (Γ a)) i j
  change T.vec w ⬝ᵥ T.vec v = _
  rw [T.vec_dot]
  simp only [w, dotProduct, mat, Matrix.mul_apply, Matrix.of_apply,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring

private def connectionGradient (h : Metric3) (n : Function3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ a, gamma3 h x a i j * partialD n a x

private theorem connectionGradient_metric {h : Metric3} {n : Function3} (hh : MatSmooth 1 h)
    {x : Space3} (hn : DifferentiableAt ℝ n (T.point x)) :
    connectionGradient (T.metric h) (n ∘ T.point) x =
      T.length⁻¹ ^ 2 • T.mat (connectionGradient h n (T.point x)) := by
  have hmul (a b : ℝ) : (T.length⁻¹ * a) * (T.length⁻¹ * b) =
      T.length⁻¹ ^ 2 * (a * b) := by ring
  ext i j
  simp only [connectionGradient, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    T.gamma_metric hh, T.partial_pull hn, hmul, ← Finset.mul_sum,
    T.connection_gradient_rotation]

theorem covHess_metric {h : Metric3} {n : Function3} (hh : MatSmooth 1 h)
    (hn : ContDiff ℝ 2 n) (x : Space3) :
    (Matrix.of fun i j => covHess (T.metric h) (n ∘ T.point) i j x) =
      T.length⁻¹ ^ 2 • T.mat (Matrix.of fun i j => covHess h n i j (T.point x)) := by
  change (Matrix.of fun i j => partialD (partialD (n ∘ T.point) j) i x) -
    connectionGradient (T.metric h) (n ∘ T.point) x = _
  rw [T.hess_pull hn, T.connectionGradient_metric hh (hn.differentiable (by decide) _),
    ← smul_sub, ← T.mat_sub]
  rfl

private theorem lapse_diagonal (B Q : Mat3) (i : Axis) :
    (∑ k, ∑ l, (B i i * B k l - B i k * B i l) * Q k l) =
      B i i * dot3 B Q - (B * Q * Bᵀ) i i := by
  rw [Matrix.mul_assoc]
  simp only [dot3, Matrix.mul_apply, Matrix.transpose_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp only [mul_assoc]
  · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem sum_lapse (c : Constants) (h : Metric3) (n : Function3) (x : Space3) :
    (∑ i, lapsePrincipal c h n i x) =
      Real.sqrt (h x).det / c.gamma *
        (((h x)⁻¹).trace * dot3 (h x)⁻¹ (Matrix.of fun i j => covHess h n i j x) -
          ((h x)⁻¹ * (Matrix.of fun i j => covHess h n i j x) * ((h x)⁻¹)ᵀ).trace) := by
  have hi (i : Axis) := lapse_diagonal (h x)⁻¹ (Matrix.of fun k l => covHess h n k l x) i
  simp only [Matrix.of_apply] at hi
  simp only [lapsePrincipal, hi, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Matrix.trace, Matrix.diag]

theorem lapse_trace (c : Constants) {h : Metric3} {n : Function3} (hh : MatSmooth 1 h)
    (hn : ContDiff ℝ 2 n) (x : Space3) :
    (∑ i, lapsePrincipal c (T.metric h) (n ∘ T.point) i x) =
      T.length⁻¹ ^ 2 * ∑ i, lapsePrincipal c h n i (T.point x) := by
  rw [sum_lapse, sum_lapse, T.covHess_metric hh hn]
  simp only [metric, T.mat_det, T.mat_inv, T.mat_transpose, dot3_trace, Matrix.mul_smul, Matrix.smul_mul,
    ← T.mat_mul, Matrix.trace_smul, T.mat_trace, smul_eq_mul]
  ring

end QG.Geometry.SpatialSimilarity
