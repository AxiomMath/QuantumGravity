import QG.Geometry.Constraints.LabelRotation
import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.WeightedTT

/-! Covariance of the momentum constraint under affine spatial similarities. -/

noncomputable section

open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

/-- The left-hand side of the momentum constraint in `Fields.Constraints`. -/
def momentumResidual (c : Constants) (z : Fields) (p : Potentials)
    (x : Space3) (i : Axis) : ℝ :=
  let h := z.metric c p
  let P := z.momentum c p
  (-2 : ℝ) * (∑ j, h x i j * (∑ k, (partialD (fun y => P y j k) k x +
    ∑ l, gamma3 h x j k l * P x k l))) + z.pi x * partialD z.phi i x

private def momentumDivergence (h P : Metric3) (x : Space3) (j : Axis) : ℝ :=
  ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)

private theorem momentumResidual_eq (c : Constants) (z : Fields) (p : Potentials) (x : Space3) :
    momentumResidual c z p x =
      (-2 : ℝ) • (z.metric c p x *ᵥ momentumDivergence (z.metric c p) (z.momentum c p) x) +
        z.pi x • (fun i => partialD z.phi i x) := rfl

private theorem momentumDivergence_similarity (T : SpatialSimilarity) {h P : Metric3}
    (hh : MatSmooth 1 h) (hP : MatSmooth 1 P) (x : Space3) :
    momentumDivergence (T.metric h) (T.length⁻¹ • T.metric P) x =
      T.length⁻¹ ^ 2 • T.vec (momentumDivergence h P (T.point x)) := by
  have hentry (k j : Axis) : entryD (T.length⁻¹ • T.metric P) k j k x =
      T.length⁻¹ * entryD (T.metric P) k j k x := by
    simp only [entryD, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, partialD_scale]
  let divP (j : Axis) := ∑ k, entryD P k j k (T.point x)
  have hdiv (i : Axis) : (∑ k, entryD (T.length⁻¹ • T.metric P) k i k x) =
      T.length⁻¹ ^ 2 * T.vec divP i := by
    simp only [hentry, ← Finset.mul_sum, T.div_metric hP, divP, pow_two, mul_assoc]
  let Γ := gamma3 h (T.point x)
  let M := P (T.point x)
  let gammaP (i : Axis) := ∑ k, ∑ l, Γ i k l * M k l
  have hconn (i : Axis) :
      (∑ k, ∑ l, gamma3 (T.metric h) x i k l * (T.length⁻¹ • T.metric P) x k l) =
        T.length⁻¹ ^ 2 * T.vec gammaP i := by
    calc
      _ = T.length⁻¹ ^ 2 * ∑ k, ∑ l, T.conn Γ i k l * T.mat M k l := by
        simp only [T.gamma_metric hh, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
          metric, Finset.mul_sum, Γ, M]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [T.conn_contract]
  have he : momentumDivergence h P (T.point x) = divP + gammaP := by
    funext i
    exact Finset.sum_add_distrib
  funext i
  rw [he]
  simp only [momentumDivergence, Finset.sum_add_distrib, hdiv, hconn]
  simp only [T.vec_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]

theorem momentum_residual (T : SpatialSimilarity) (c : Constants) (z : Fields) (p : Potentials)
    (hh : MatSmooth 1 (z.metric c p)) (hP : MatSmooth 1 (z.momentum c p))
    (hφ : Differentiable ℝ z.phi) (hY : ∀ i, Differentiable ℝ (p.Y i)) (x : Space3) :
    momentumResidual c (T.data z) (T.potentials p) x =
      T.length⁻¹ ^ 2 • T.vec (momentumResidual c z p (T.point x)) := by
  have hgrad : (fun i => partialD (T.data z).phi i x) =
      T.length⁻¹ • T.vec (fun i => partialD z.phi i (T.point x)) :=
    funext fun i => T.partial_pull (hφ (T.point x)) i
  have hπ : (T.data z).pi x = T.length⁻¹ * z.pi (T.point x) := rfl
  rw [momentumResidual_eq, momentumResidual_eq, T.data_metric, T.data_momentum z c p hY,
    T.momentumDivergence_similarity hh hP, hgrad, hπ]
  simp only [metric, Matrix.mulVec_smul, T.mat_vec, T.vec_add, T.vec_smul, smul_add, smul_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end QG.Geometry.SpatialSimilarity
