import QG.Scalar.Scattering.Trees.Vertices.WardDeterminant
import QG.Scalar.Scattering.Trees.Vertices.WardDensity

/-! The divergence term in the variation of the Einstein density. -/

noncomputable section
open scoped BigOperators Matrix
namespace QG.Scalar.Scattering.WardFrame
open QG.ScalarModel

variable {R : Type} [CommRing R] (D : WardFrame R)

theorem dMat_inv {g h : Tensor R} (gh : g * h = 1) (hg : h * g = 1)
    {Γ : Index → Tensor R} (hc : D.Compatible g Γ) (i : Index) :
    D.dMat i h = -(Γ i * h) - h * (Γ i)ᵀ := by
  have he := congrArg (D.dMat i) gh
  rw [D.dMat_mul, D.dMat_one, hc i] at he
  have he' := congrArg (fun T : Tensor R => h * T) he
  simp only [mul_add, add_mul, ← mul_assoc, hg, one_mul, mul_zero] at he'
  rw [mul_assoc (h * (Γ i)ᵀ), gh, mul_one] at he'
  linear_combination (norm := abel) he'

def weightedDerivative (Γ : Index → Tensor R) (W : Tensor R) (a i j : Index) : R :=
  (Γ a).trace * W i j - ∑ b, (Γ a i b * W b j + W i b * Γ a j b)

theorem d_weighted_inverse {g h : Tensor R} (gh : g * h = 1) (hg : h * g = 1)
    {Γ : Index → Tensor R} (hc : D.Compatible g Γ) (V half : R) (hhalf : half + half = 1)
    (hV : IsUnit V) (hvol : V * V = -g.det) (a i j : Index) :
    D.diff a ((V • h : Tensor R) i j) = weightedDerivative Γ (V • h) a i j := by
  rw [← D.dMat_apply, D.dMat_smul, D.dMat_inv gh hg hc,
    D.diff_volume a half V hhalf hV g h gh hg hvol hc]
  simp only [weightedDerivative, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum, mul_sub, mul_neg]
  simp only [Finset.sum_add_distrib, mul_assoc, mul_left_comm V]
  abel

def deltaCurvature (Γ U : Index → Tensor R) (a j : Index) : Tensor R :=
  D.dMat a (U j) - D.dMat j (U a) +
    (U a * Γ j + Γ a * U j - U j * Γ a - Γ j * U a)

def deltaRicci (Γ U : Index → Tensor R) : Tensor R :=
  Matrix.of fun i j => ∑ a, D.deltaCurvature Γ U a j a i

theorem ricci_add_of_squarezero (Γ U : Index → Tensor R)
    (hU : ∀ a b, U a * U b = 0) :
    D.ricci (fun a => Γ a + U a) = D.ricci Γ + D.deltaRicci Γ U := by
  ext i j
  simp only [ricci, deltaRicci, Matrix.of_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have h : D.curvature (fun a => Γ a + U a) a j = D.curvature Γ a j + D.deltaCurvature Γ U a j := by
    unfold curvature deltaCurvature
    simp only [D.dMat_add, add_mul, mul_add, hU, add_zero]
    abel
  rw [h, Matrix.add_apply]

def palatiniCurrent (U : Index → Tensor R) (W : Tensor R) (a : Index) : R :=
  (∑ i, ∑ j, W i j * U j a i) - ∑ i, ∑ j, W i a * U j j i

theorem sum_index_components (f : Index → R) : (∑ a, f a) = f 0 + (f 1 + (f 2 + f 3)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem palatini_contracted (Γ U : Index → Tensor R) (W : Tensor R) (ht : TorsionFree Γ)
    (hW : ∀ a i j, D.diff a (W i j) = weightedDerivative Γ W a i j) :
    contract W (D.deltaRicci Γ U) = ∑ a, D.diff a (palatiniCurrent U W a) := by
  simp only [contract_entries, deltaRicci, deltaCurvature, palatiniCurrent, Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dMat_apply, map_sub, map_sum, D.product, hW,
    weightedDerivative, Matrix.trace, Matrix.diag]
  simp only [sum_index_components, ht 0 1 0, ht 1 1 0, ht 2 1 0, ht 3 1 0,
    ht 0 2 0, ht 1 2 0, ht 2 2 0, ht 3 2 0, ht 0 2 1, ht 1 2 1, ht 2 2 1, ht 3 2 1,
    ht 0 3 0, ht 1 3 0, ht 2 3 0, ht 3 3 0, ht 0 3 1, ht 1 3 1, ht 2 3 1, ht 3 3 1,
    ht 0 3 2, ht 1 3 2, ht 2 3 2, ht 3 3 2]
  ring1

end QG.Scalar.Scattering.WardFrame
