import QG.Scalar.Scattering.Trees.Vertices.WardPalatini

/-! Differential-ring Euler expressions and their scalar divergence. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering.WardFrame
open QG.ScalarModel

variable {R : Type} [CommRing R] (D : WardFrame R)

def box (h : Tensor R) (Γ : Index → Tensor R) (φ : R) : R :=
  ∑ i, ∑ j, h i j * (D.diff i (D.diff j φ) - ∑ a, Γ i a j * D.diff a φ)

def traceAdjust (half : R) (g h T : Tensor R) : Tensor R :=
  T - (half * contract h T) • g

def metricEuler (α half V : R) (g h : Tensor R) (φ : R) : Tensor R :=
  let T := α • D.ricci (D.connection half g h) - half • D.scalarGradient φ
  (-(V • (h * traceAdjust half g h T * h)))

def scalarCurrent (W : Tensor R) (φ q : R) (i : Index) : R :=
  ∑ j, W i j * q * D.diff j φ

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem scalar_integration (Γ : Index → Tensor R) (W : Tensor R) (φ q : R)
    (ht : TorsionFree Γ)
    (hW : ∀ a i j, D.diff a (W i j) = weightedDerivative Γ W a i j) :
    (∑ i, D.diff i (D.scalarCurrent W φ q i)) =
      (∑ i, ∑ j, W i j * (D.diff i q * D.diff j φ)) + q * D.box W Γ φ := by
  simp only [scalarCurrent, box, map_sum, D.product, hW, weightedDerivative, Matrix.trace, Matrix.diag]
  simp only [sum_index_components, ht 0 1 0, ht 1 1 0, ht 2 1 0, ht 3 1 0,
    ht 0 2 0, ht 1 2 0, ht 2 2 0, ht 3 2 0, ht 0 2 1, ht 1 2 1, ht 2 2 1, ht 3 2 1,
    ht 0 3 0, ht 1 3 0, ht 2 3 0, ht 3 3 0, ht 0 3 1, ht 1 3 1, ht 2 3 1, ht 3 3 1,
    ht 0 3 2, ht 1 3 2, ht 2 3 2, ht 3 3 2]
  ring1

theorem box_smul (V : R) (h : Tensor R) (Γ : Index → Tensor R) (φ : R) :
    D.box (V • h) Γ φ = V * D.box h Γ φ := by
  simp only [box, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem contract_add (h S T : Tensor R) : contract h (S + T) = contract h S + contract h T := by
  simp only [contract, Matrix.mul_add, Matrix.trace_add]

theorem contract_smul (h T : Tensor R) (z : R) : contract h (z • T) = z * contract h T := by
  simp only [contract, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem contract_smul_left (h T : Tensor R) (z : R) : contract (z • h) T = z * contract h T := by
  simp only [contract, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem contract_sub (h S T : Tensor R) : contract h (S - T) = contract h S - contract h T := by
  simp only [contract, Matrix.mul_sub, Matrix.trace_sub]

theorem contract_sub_left (h H T : Tensor R) : contract (h - H) T = contract h T - contract H T := by
  simp only [contract, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem contract_add_left (h H T : Tensor R) : contract (h + H) T = contract h T + contract H T := by
  simp only [contract, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

theorem contract_neg_left (h T : Tensor R) : contract (-h) T = -contract h T := by
  simp only [contract, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]

theorem traceAdjust_weighted_sub (half x y : R) (g h S T : Tensor R) :
    traceAdjust half g h (x • S - y • T) = x • traceAdjust half g h S - y • traceAdjust half g h T := by
  simp only [traceAdjust, contract_sub, contract_smul, mul_sub, sub_smul, smul_sub, smul_smul]
  rw [mul_left_comm half x, mul_left_comm half y, sub_sub_sub_comm]

theorem scalar_gradient_variation (half : R) (hhalf : half + half = 1) (W : Tensor R)
    (hs : Wᵀ = W) (φ q : R) :
    half * contract W (Matrix.of fun i j => D.diff i q * D.diff j φ + D.diff i φ * D.diff j q) =
      ∑ i, ∑ j, W i j * (D.diff i q * D.diff j φ) := by
  have hs' (i j : Index) : W j i = W i j := congrArg (fun M : Tensor R => M i j) hs
  have he : (∑ i, ∑ j, W i j * (D.diff i φ * D.diff j q)) =
      ∑ i, ∑ j, W i j * (D.diff i q * D.diff j φ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs' i j, mul_comm (D.diff j φ)]
  rw [contract_entries]
  simp only [Matrix.of_apply, mul_add, Finset.sum_add_distrib, he, ← add_mul, hhalf, one_mul]

end QG.Scalar.Scattering.WardFrame
