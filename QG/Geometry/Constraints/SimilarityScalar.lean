import QG.Geometry.Constraints.StressRotation
import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.WeightedTT

/-! Metric bounds and the scalar constraint under spatial similarities. -/

noncomputable section
open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

theorem mat_posDef {A : Mat3} (h : A.PosDef) : (T.mat A).PosDef := by
  have hR : Function.Injective (T.Rᵀ).mulVec := by
    intro u v huv
    have he := congrArg T.R.mulVec huv
    simpa only [Matrix.mulVec_mulVec, T.ortho', Matrix.one_mulVec] using he
  simpa only [mat, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    using h.conjTranspose_mul_mul_same hR

theorem mat_bounds {A : Mat3}
    (h : (A - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧ ((2 : ℝ) • (1 : Mat3) - A).PosDef) :
    (T.mat A - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
      ((2 : ℝ) • (1 : Mat3) - T.mat A).PosDef := by
  simpa only [T.mat_sub, T.mat_smul, T.mat_one] using
    And.intro (T.mat_posDef h.1) (T.mat_posDef h.2)

/-- The scalar left-hand side in `Fields.Constraints`. -/
def scalarResidual (c : Constants) (z : Fields) (p : Potentials) (x : Space3) : ℝ :=
  let h := z.metric c p
  let P := z.momentum c p
  let v := Real.sqrt (h x).det
  let πs := z.pi x
  let dφ := fun i => partialD z.phi i x
  c.gamma / v * (dot3 (P x) (h x * P x * h x) - (dot3 (h x) (P x)) ^ 2 / 2) -
    v / c.gamma * scalar3 h x + πs ^ 2 / (2 * v) +
    v / 2 * (∑ i, ∑ j, (h x)⁻¹ i j * dφ i * dφ j)

theorem scalar_residual (c : Constants) (z : Fields) (p : Potentials)
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ y, 0 < (z.metric c p y).det)
    (hφ : Differentiable ℝ z.phi) (hY : ∀ i, Differentiable ℝ (p.Y i)) (x : Space3) :
    scalarResidual c (T.data z) (T.potentials p) x =
      T.length⁻¹ ^ 2 * scalarResidual c z p (T.point x) := by
  have hgrad : (∑ i, ∑ j, (T.metric (z.metric c p) x)⁻¹ i j *
        partialD (T.data z).phi i x * partialD (T.data z).phi j x) =
      T.length⁻¹ ^ 2 * ∑ i, ∑ j, (z.metric c p (T.point x))⁻¹ i j *
        partialD z.phi i (T.point x) * partialD z.phi j (T.point x) := by
    simp only [metric, T.mat_inv]
    exact T.gradient_pair _ (hφ (T.point x)) (hφ (T.point x))
  simp only [scalarResidual, T.data_metric, T.data_momentum z c p hY,
    T.scalar_metric hh hd, hgrad]
  simp only [metric, T.mat_det, Pi.smul_apply, data, dot3_trace, Matrix.transpose_smul,
    T.mat_transpose, Matrix.mul_smul, Matrix.smul_mul, ← T.mat_mul, Matrix.trace_smul,
    T.mat_trace, smul_smul, smul_eq_mul]
  ring

end QG.Geometry.SpatialSimilarity
