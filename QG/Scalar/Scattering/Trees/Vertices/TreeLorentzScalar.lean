import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzConnection

/-! Transport of the covariant scalar Hessian and invariance of its contraction. -/

open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

private def bareHessian (d : Finset ι → Index → K) (φ : Finset ι → K) (A : Finset ι) :
    TreeMatrix K :=
  Matrix.of fun i j => d A i * (d A j * φ A)

private def gammaGradient (Γ : Index → Index → Index → Finset ι → K)
    (d : Finset ι → Index → K) (φ : Finset ι → K) (A : Finset ι) : TreeMatrix K :=
  ∑ B ∈ A.powerset, Matrix.of fun i j => ((φ (A \ B) • d (A \ B)) ᵥ* gammaMatrix Γ i B) j

private def scalarHessian (Γ : Index → Index → Index → Finset ι → K)
    (d : Finset ι → Index → K) (φ : Finset ι → K) (A : Finset ι) : TreeMatrix K :=
  bareHessian d φ A - gammaGradient Γ d φ A

omit [DecidableEq ι] in
private theorem bareHessian_transport (Q : TreeMatrix K) (d : Finset ι → Index → K)
    (φ : Finset ι → K) (A : Finset ι) :
    bareHessian (pullDerivative Q d) φ A = pullJet Q (bareHessian d φ) A := by
  ext i j
  simp only [pullJet_apply, bareHessian, Matrix.of_apply, pullDerivative]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

omit [DecidableEq ι] in
private theorem grad_vecMul (Q : TreeMatrix K) (d : Finset ι → Index → K) (A : Finset ι) :
    pullDerivative Q d A = d A ᵥ* Q := by
  funext i
  simp only [pullDerivative, Matrix.vecMul, dotProduct, mul_comm]

private theorem gammaGradient_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (d : Finset ι → Index → K) (φ : Finset ι → K)
    (Γ Γ' : Index → Index → Index → Finset ι → K)
    (hΓ : ∀ i B, gammaMatrix Γ' i B = P * (∑ r, Q r i • gammaMatrix Γ r B) * Q)
    (A : Finset ι) :
    gammaGradient Γ' (pullDerivative Q d) φ A = pullJet Q (gammaGradient Γ d φ) A := by
  simp only [gammaGradient, pullJet, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun B _ => ?_
  let v := φ (A \ B) • d (A \ B)
  have hv : φ (A \ B) • pullDerivative Q d (A \ B) = v ᵥ* Q := by
    rw [grad_vecMul, Matrix.smul_vecMul]
  ext i j
  simp only [Matrix.of_apply, hv, hΓ]
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul v Q P,
    hQP, Matrix.vecMul_one, Matrix.vecMul_sum, Matrix.sum_vecMul]
  simp only [Matrix.vecMul_smul, Matrix.smul_vecMul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun a _ => by dsimp only [v, Pi.smul_apply, smul_eq_mul]; ring

private theorem jetBox_trace (d : Finset ι → Index → K) (h : JetTensor ι K)
    (Γ : Index → Index → Index → Finset ι → K) (φ : Finset ι → K) (A : Finset ι) :
    jetBox d h Γ φ A = jetTrace h (scalarHessian Γ d φ) A := by
  simp only [jetBox, jetTrace, scalarHessian, bareHessian, gammaGradient, jetMul, jetD,
    Matrix.of_apply, Matrix.sum_apply, Matrix.sub_apply, gammaMatrix, Matrix.vecMul, dotProduct,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun B _ => ?_
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun a _ => by ring

theorem jetBox_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (d : Finset ι → Index → K) (h : JetTensor ι K) (φ : Finset ι → K)
    (Γ Γ' : Index → Index → Index → Finset ι → K)
    (hΓ : ∀ i B, gammaMatrix Γ' i B = P * (∑ r, Q r i • gammaMatrix Γ r B) * Q)
    (A : Finset ι) :
    jetBox (pullDerivative Q d) (pushJet P h) Γ' φ A = jetBox d h Γ φ A := by
  have hs : scalarHessian Γ' (pullDerivative Q d) φ = pullJet Q (scalarHessian Γ d φ) := by
    funext B
    simp only [scalarHessian, bareHessian_transport, gammaGradient_transport P Q hQP d φ Γ Γ' hΓ,
      pullJet, Matrix.mul_sub, Matrix.sub_mul]
  rw [jetBox_trace, jetBox_trace, hs, jetTrace_transport P Q hQP]

end QG.Scalar.Scattering
