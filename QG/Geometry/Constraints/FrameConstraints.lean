import QG.Geometry.Constraints.WittenCoefficients

/-! The Hamiltonian and momentum constraints in orthonormal components.
The stress S here is K − tr(K)I. The scalar-field gradient is a
covector, pulled back by the frame. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def frameGradient (e : Metric3) (φ : Function3) (x : Space3) (a : Axis) :=
  ∑ i, e x i a * partialD φ i x

theorem dot3_trace (M N : Mat3) : dot3 M N = (Mᵀ * N).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, dot3]
  rw [Finset.sum_comm]

theorem frame_trace {M P F : Mat3} (hf : Fᵀ * F = M) :
    (F * P * Fᵀ).trace = dot3 M P := by
  rw [dot3_trace, ← hf, transpose_mul, transpose_transpose, trace_mul_comm,
    ← Matrix.mul_assoc]

theorem frame_dot {M P F : Mat3} (hf : Fᵀ * F = M) :
    dot3 (F * P * Fᵀ) (F * P * Fᵀ) = dot3 P (M * P * M) := by
  rw [dot3_trace, dot3_trace, ← hf, transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (F : Mat3)]
  simp only [Matrix.mul_assoc]

theorem frame_gradient_square {h F e : Metric3} (H : OrthoFrame h F e)
    (φ : Function3) (x : Space3) :
    ∑ a, (frameGradient e φ x a)^2 =
      ∑ i, ∑ j, (h x)⁻¹ i j * partialD φ i x * partialD φ j x := by
  simp only [frameGradient, sq, Finset.sum_mul, Finset.mul_sum, H.inverse, Matrix.mul_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

variable {c : Constants} {z : Label} {p : Potentials} {F e : Metric3}

theorem scalar_frame (hc : Constraints c z p) (H : OrthoFrame (metric c z p) F e)
    (x : Space3) :
    let v := Real.sqrt (metric c z p x).det
    let S := frameStress c (metric c z p) (piTensor c z p) F x
    scalar3 (metric c z p) x = dot3 S S - S.trace ^ 2 / 2 +
      c.gamma / 2 * ((z.2.2 x / v)^2 + ∑ a, (frameGradient e z.1.2 x a)^2) := by
  let h := metric c z p
  let P := piTensor c z p
  let v := Real.sqrt (h x).det
  let T := F x * P x * (F x)ᵀ
  have hdot (r : ℝ) : dot3 (r • T) (r • T) = r^2 * dot3 (P x) (h x * P x * h x) := by
    rw [← frame_dot (H.square x)]
    change dot3 (r • T) (r • T) = r^2 * dot3 T T
    simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  dsimp only [frameStress]
  rw [hdot, trace_smul, frame_trace (H.square x), smul_eq_mul,
    frame_gradient_square H]
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr (H.det x)).ne'
  have hg := (gamma_pos c).ne'
  have hh := (hc x).2.1
  change _ = 0 at hh
  change scalar3 h x = (c.gamma / v)^2 * dot3 (P x) (h x * P x * h x) -
    (c.gamma / v * dot3 (h x) (P x))^2 / 2 +
    c.gamma / 2 * ((z.2.2 x / v)^2 + ∑ i, ∑ j, (h x)⁻¹ i j *
      partialD z.1.2 i x * partialD z.1.2 j x)
  change c.gamma / v * (dot3 (P x) (h x * P x * h x) - (dot3 (h x) (P x))^2 / 2) -
    v / c.gamma * scalar3 h x + z.2.2 x ^ 2 / (2 * v) + v / 2 *
    (∑ i, ∑ j, (h x)⁻¹ i j * partialD z.1.2 i x * partialD z.1.2 j x) = 0 at hh
  field_simp at hh ⊢
  linear_combination -hh

theorem momentum_frame (hc : Constraints c z p) (H : OrthoFrame (metric c z p) F e)
    (x : Space3) (a : Axis) :
    let h := metric c z p
    let P := piTensor c z p
    let D := fun j => ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)
    (∑ j, F x a j * D j) = z.2.2 x / 2 * frameGradient e z.1.2 x a := by
  let h := metric c z p
  let P := piTensor c z p
  let D := fun j => ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)
  have he (i : Axis) : (∑ j, h x i j * D j) = z.2.2 x / 2 * partialD z.1.2 i x := by
    dsimp only [D, h, P, entryD]
    linear_combination -1/2 * (hc x).2.2 i
  have hf (j : Axis) : (∑ i, e x i a * h x i j) = F x a j := by
    change ((e x)ᵀ * h x) a j = _
    rw [show h x = (F x)ᵀ * F x from (H.square x).symm, ← Matrix.mul_assoc,
      ← transpose_mul, H.left x, transpose_one, Matrix.one_mul]
  calc
    _ = ∑ j, (∑ i, e x i a * h x i j) * D j := by simp only [hf]; rfl
    _ = ∑ i, e x i a * (∑ j, h x i j * D j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp only [he, frameGradient, Finset.mul_sum, mul_left_comm _ (z.2.2 x / 2)]

end QG.Geometry
