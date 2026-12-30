import QG.Scalar.Scattering.Trees.Vertices.JetTree

/-! Tensor contractions and assembly of the finite action under a constant
change of coordinates. -/

open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

abbrev TreeMatrix (K : Type) := Matrix Index Index K

def pullJet (Q : TreeMatrix K) (g : JetTensor ι K) : JetTensor ι K :=
  fun B => Qᵀ * g B * Q

def pushJet (P : TreeMatrix K) (h : JetTensor ι K) : JetTensor ι K :=
  fun B => P * h B * Pᵀ

theorem jetMatrixMul_sandwich (S L R T : TreeMatrix K) (hRL : R * L = 1)
    (f g : JetTensor ι K) (A : Finset ι) :
    jetMatrixMul (fun B => S * f B * R) (fun B => L * g B * T) A =
      S * jetMatrixMul f g A * T := by
  simp only [jetMatrixMul, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  calc
    _ = S * f B * (R * L) * g (A \ B) * T := by simp only [Matrix.mul_assoc]
    _ = _ := by simp [hRL, Matrix.mul_assoc]

theorem jetMatrixScale_sandwich (L R : TreeMatrix K) (f : Finset ι → K)
    (g : JetTensor ι K) (A : Finset ι) :
    jetMatrixScale f (fun B => L * g B * R) A = L * jetMatrixScale f g A * R := by
  simp only [jetMatrixScale, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem matrixPair_trace (X Y : TreeMatrix K) :
    (∑ i, ∑ j, X i j * Y i j) = (Xᵀ * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem matrixPair_transport (P Q X Y : TreeMatrix K) (hQP : Q * P = 1) :
    (∑ i, ∑ j, (P * X * Pᵀ) i j * (Qᵀ * Y * Q) i j) =
      ∑ i, ∑ j, X i j * Y i j := by
  have ht : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  rw [matrixPair_trace, matrixPair_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = (P * (Xᵀ * (Pᵀ * Qᵀ) * Y) * Q).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.trace_mul_cycle, hQP, ht]
      simp

theorem jetTrace_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (h R : JetTensor ι K) (A : Finset ι) :
    jetTrace (pushJet P h) (pullJet Q R) A = jetTrace h R A := by
  simp only [jetTrace, jetMul, pullJet, pushJet]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Index)) (t := A.powerset)]
  exact Finset.sum_congr rfl fun B _ => matrixPair_transport P Q (h B) (R (A \ B)) hQP

theorem jetTraceAdjust_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (half : K) (g h R : JetTensor ι K) (A : Finset ι) :
    jetTraceAdjust half (pullJet Q g) (pushJet P h) (pullJet Q R) A =
      pullJet Q (jetTraceAdjust half g h R) A := by
  simp only [jetTraceAdjust, jetTrace_transport P Q hQP]
  change Qᵀ * R A * Q - jetMatrixScale _ (fun B => Qᵀ * g B * Q) A = _
  rw [jetMatrixScale_sandwich]
  simp only [pullJet, jetTraceAdjust, Matrix.mul_sub, Matrix.sub_mul]

theorem jetEuler_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (vertex curvatureScale half : K) (g h R T : JetTensor ι K)
    (volume box : Finset ι → K) (A : Finset ι) :
    jetEuler vertex curvatureScale half (pullJet Q g) (pushJet P h)
      (pullJet Q R) (pullJet Q T) volume box A =
      let e := jetEuler vertex curvatureScale half g h R T volume box A
      (P * e.1 * Pᵀ, e.2) := by
  have ht : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  simp only [jetEuler, jetTraceAdjust_transport P Q hQP]
  refine Prod.ext ?_ rfl
  let J : JetTensor ι K := fun B =>
    -curvatureScale • jetTraceAdjust half g h R B + half • jetTraceAdjust half g h T B
  have hJ (B : Finset ι) :
      -curvatureScale • pullJet Q (jetTraceAdjust half g h R) B +
        half • pullJet Q (jetTraceAdjust half g h T) B = Qᵀ * J B * Q := by
    simp only [pullJet, J, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hJ]
  have hleft : jetMatrixMul (pushJet P h) (fun B => Qᵀ * J B * Q) =
      fun B => P * jetMatrixMul h J B * Q :=
    funext (jetMatrixMul_sandwich P Qᵀ Pᵀ Q ht h J)
  rw [hleft]
  have hright (B : Finset ι) :
      jetMatrixMul (fun C => P * jetMatrixMul h J C * Q) (pushJet P h) B =
        P * jetMatrixMul (jetMatrixMul h J) h B * Pᵀ :=
    jetMatrixMul_sandwich P P Q Pᵀ hQP (jetMatrixMul h J) h B
  have hsmul (M : TreeMatrix K) :
      vertex • (P * M * Pᵀ) = P * (vertex • M) * Pᵀ := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  simp_rw [hright, hsmul]
  exact jetMatrixScale_sandwich P Pᵀ _ _ A

theorem jetLagrangian_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (curvatureScale half : K) (h R T : JetTensor ι K)
    (volume : Finset ι → K) (A : Finset ι) :
    jetLagrangian curvatureScale half (pushJet P h) (pullJet Q R) (pullJet Q T) volume A =
      jetLagrangian curvatureScale half h R T volume A := by
  have ht : (fun B => curvatureScale • pullJet Q R B - half • pullJet Q T B) =
      pullJet Q (fun B => curvatureScale • R B - half • T B) := by
    funext B
    simp only [pullJet, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [jetLagrangian, ht]
  congr 1
  exact funext (jetTrace_transport P Q hQP _ _)

end QG.Scalar.Scattering
