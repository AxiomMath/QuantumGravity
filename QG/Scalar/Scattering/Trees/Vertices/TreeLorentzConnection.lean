import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzAction

/-! Constant-coordinate covariance of the Christoffel and gradient jets. -/

open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

def pullDerivative (Q : TreeMatrix K) (d : Finset ι → Index → K) (A : Finset ι) (i : Index) : K :=
  ∑ r, Q r i * d A r

omit [DecidableEq ι] in
theorem pullJet_apply (Q : TreeMatrix K) (g : JetTensor ι K) (A : Finset ι) (i j : Index) :
    pullJet Q g A i j = ∑ r, ∑ s, Q r i * Q s j * g A r s := by
  simp only [pullJet, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

private def lowerGamma (d : Finset ι → Index → K) (g : JetTensor ι K)
    (i : Index) (A : Finset ι) : TreeMatrix K :=
  Matrix.of fun b j => d A i * g A b j + d A j * g A b i - d A b * g A i j

omit [DecidableEq ι] in
private theorem lowerGamma_transport (Q : TreeMatrix K) (d : Finset ι → Index → K)
    (g : JetTensor ι K) (i : Index) (A : Finset ι) :
    lowerGamma (pullDerivative Q d) (pullJet Q g) i A =
      ∑ r, Q r i • pullJet Q (lowerGamma d g r) A := by
  ext b j
  simp only [lowerGamma, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pullJet_apply,
    pullDerivative, Matrix.of_apply]
  have h₁ :
      (∑ r, Q r i * d A r) * (∑ s, ∑ t, Q s b * Q t j * g A s t) =
        ∑ r, ∑ s, ∑ t, Q r i * (Q s b * Q t j * (d A r * g A s t)) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => by ring
  have h₂ :
      (∑ t, Q t j * d A t) * (∑ s, ∑ r, Q s b * Q r i * g A s r) =
        ∑ r, ∑ s, ∑ t, Q r i * (Q s b * Q t j * (d A t * g A s r)) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  have h₃ :
      (∑ s, Q s b * d A s) * (∑ r, ∑ t, Q r i * Q t j * g A r t) =
        ∑ r, ∑ s, ∑ t, Q r i * (Q s b * Q t j * (d A s * g A r t)) := by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => by ring
  rw [h₁, h₂, h₃]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

def gammaMatrix (Γ : Index → Index → Index → Finset ι → K)
    (i : Index) (A : Finset ι) : TreeMatrix K :=
  Matrix.of fun a j => Γ a i j A

theorem gammaMatrix_eq (half : K) (d : Finset ι → Index → K) (g h : JetTensor ι K)
    (i : Index) (A : Finset ι) :
    gammaMatrix (jetChristoffel half d g h) i A = half • jetMatrixMul h (lowerGamma d g i) A := by
  ext a j
  simp only [gammaMatrix, Matrix.of_apply, jetChristoffel, jetMul, jetD,
    jetMatrixMul, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    lowerGamma]
  rw [Finset.sum_comm]

theorem gammaMatrix_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (half : K) (d : Finset ι → Index → K) (g h : JetTensor ι K) (i : Index) (A : Finset ι) :
    gammaMatrix (jetChristoffel half (pullDerivative Q d) (pullJet Q g) (pushJet P h)) i A =
      P * (∑ r, Q r i • gammaMatrix (jetChristoffel half d g h) r A) * Q := by
  have ht : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  simp only [gammaMatrix_eq, jetMatrixMul, lowerGamma_transport, pushJet, pullJet,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [Finset.sum_comm (s := A.powerset) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun B _ => ?_
  simp only [smul_smul]
  rw [mul_comm half]
  apply congrArg (fun M : TreeMatrix K => (_ : K) • M)
  calc
    _ = P * (h B * (Pᵀ * Qᵀ) * lowerGamma d g r (A \ B)) * Q := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ht, Matrix.mul_one]

theorem jetGradProduct_transport (Q : TreeMatrix K) (d : Finset ι → Index → K)
    (φ : Finset ι → K) (A : Finset ι) :
    jetGradProduct (pullDerivative Q d) φ A = pullJet Q (jetGradProduct d φ) A := by
  ext i j
  simp only [pullJet_apply, jetGradProduct, Matrix.of_apply, jetMul, jetD, pullDerivative,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun B _ => by ring

end QG.Scalar.Scattering
