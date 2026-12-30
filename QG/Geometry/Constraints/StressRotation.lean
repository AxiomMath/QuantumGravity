import QG.Geometry.Constraints.ConnectionRotation
import QG.Geometry.Constraints.GaugeExpression

/-! Scalar curvature and the traced unit-lapse stress under spatial similarities. -/

noncomputable section
open Matrix

namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity)

private theorem dot_scale_right (r : ℝ) (A B : Mat3) :
    dot3 A (r • B) = r * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem dot_scale_left (r : ℝ) (A B : Mat3) :
    dot3 (r • A) B = r * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem scalar_metric {h : Metric3} (hh : MatSmooth 2 h) (hd : ∀ x, 0 < (h x).det)
    (x : Space3) :
    scalar3 (T.metric h) x = T.length⁻¹ ^ 2 * scalar3 h (T.point x) := by
  change dot3 (T.mat (h (T.point x)))⁻¹ (Matrix.of (ricci3 (T.metric h) x)) = _
  rw [T.ricci_metric hh hd, T.mat_inv, dot_scale_right, T.mat_dot]
  rfl

private theorem gradient_vector {f : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f (T.point x)) :
    (fun i => partialD (f ∘ T.point) i x) =
      T.length⁻¹ • T.vec (fun i => partialD f i (T.point x)) :=
  funext fun i => T.partial_pull hf i

private theorem gradient_pair_eq (A : Mat3) (a b : Axis → ℝ) :
    (∑ i, ∑ j, A i j * a i * b j) = a ⬝ᵥ (A *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gradient_pair (A : Mat3) {f g : Function3} {x : Space3}
    (hf : DifferentiableAt ℝ f (T.point x)) (hg : DifferentiableAt ℝ g (T.point x)) :
    (∑ i, ∑ j, T.mat A i j * partialD (f ∘ T.point) i x * partialD (g ∘ T.point) j x) =
      T.length⁻¹ ^ 2 *
        ∑ i, ∑ j, A i j * partialD f i (T.point x) * partialD g j (T.point x) := by
  rw [gradient_pair_eq, gradient_pair_eq, T.gradient_vector hf, T.gradient_vector hg,
    Matrix.mulVec_smul, T.mat_vec, dotProduct_smul, smul_dotProduct, T.vec_dot]
  simp only [pow_two, smul_eq_mul, mul_assoc]

private def stressTrace (c : Constants) (H P Ric : Mat3) (a : Axis → ℝ) (π S : ℝ) : ℝ :=
  let B := H⁻¹
  let v := Real.sqrt H.det
  let tr := dot3 H P
  let u := B *ᵥ a
  v / c.gamma * ((B * Ric * Bᵀ).trace - B.trace * S / 2) +
  c.gamma / v * (2 * (P * H * P).trace - tr * P.trace -
    B.trace * (dot3 P (H * P * H) - tr ^ 2 / 2) / 2) +
  v * (((a ⬝ᵥ u) - (π / v) ^ 2) * B.trace / 4 - (u ⬝ᵥ u) / 2)

private theorem ricci_diagonal (B Ric : Mat3) (i : Axis) :
    (∑ k, ∑ l, B i k * B i l * Ric k l) = (B * Ric * Bᵀ) i i := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem sum_stress (c : Constants) (z : Fields) (p : Potentials) (x : Space3) :
    (∑ i, unitStress c z p i x) =
      stressTrace c (z.metric c p x) (z.momentum c p x)
        (Matrix.of (ricci3 (z.metric c p) x)) (fun i => partialD z.phi i x)
        (z.pi x) (scalar3 (z.metric c p) x) := by
  let B := (z.metric c p x)⁻¹
  let Ric := Matrix.of (ricci3 (z.metric c p) x)
  let a := fun i => partialD z.phi i x
  have hRic (i : Axis) :
      (∑ k, ∑ l, B i k * B i l * ricci3 (z.metric c p) x k l) = (B * Ric * Bᵀ) i i :=
    ricci_diagonal B Ric i
  have hnorm i : (∑ k, B i k * a k) ^ 2 = ((B *ᵥ a) i) * ((B *ᵥ a) i) := by
    simp only [Matrix.mulVec, dotProduct, pow_two]
  simp only [B, Ric] at hRic
  simp only [B, a] at hnorm
  simp only [unitStress, stressTrace, hRic, gradient_pair_eq, hnorm,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div, Matrix.trace, Matrix.diag, dotProduct]

private theorem stressTrace_transform (c : Constants) (H P Ric : Mat3) (a : Axis → ℝ)
    (π S r : ℝ) :
    stressTrace c (T.mat H) (r • T.mat P) (r ^ 2 • T.mat Ric)
        (r • T.vec a) (r * π) (r ^ 2 * S) =
      r ^ 2 * stressTrace c H P Ric a π S := by
  simp only [stressTrace, T.mat_inv, T.mat_det, T.mat_transpose, Matrix.mul_smul, Matrix.smul_mul,
    ← T.mat_mul, Matrix.trace_smul, smul_smul, T.mat_trace, dot_scale_left, dot_scale_right,
    T.mat_dot, Matrix.mulVec_smul, T.mat_vec, smul_dotProduct, dotProduct_smul,
    T.vec_dot, smul_eq_mul]
  ring

theorem unitStress_trace (c : Constants) (z : Fields) (p : Potentials)
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ x, 0 < (z.metric c p x).det)
    (hφ : Differentiable ℝ z.phi)
    (hm : (T.data z).metric c (T.potentials p) = T.metric (z.metric c p))
    (hP : (T.data z).momentum c (T.potentials p) = T.length⁻¹ • T.metric (z.momentum c p))
    (x : Space3) :
    (∑ i, unitStress c (T.data z) (T.potentials p) i x) =
      T.length⁻¹ ^ 2 * ∑ i, unitStress c z p i (T.point x) := by
  rw [sum_stress, sum_stress, hm, hP, T.ricci_metric hh hd, T.scalar_metric hh hd]
  have ha : (fun i => partialD (T.data z).phi i x) =
      T.length⁻¹ • T.vec (fun i => partialD z.phi i (T.point x)) :=
    T.gradient_vector (hφ (T.point x))
  rw [ha]
  exact T.stressTrace_transform c _ _ _ _ _ _ _

end QG.Geometry.SpatialSimilarity
