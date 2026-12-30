import QG.Scalar.Scattering.Trees.Vertices.TreeLorentzConnection

/-! Curvature transport in the finite action, followed by the Ricci contraction. -/

open scoped Matrix
namespace QG.Scalar.Scattering
open ScalarModel

variable {ι K : Type} [DecidableEq ι] [CommRing K]

private def mixedPull (P Q : TreeMatrix K) (γ : Index → JetTensor ι K)
    (i : Index) (A : Finset ι) : TreeMatrix K := P * (∑ r, Q r i • γ r A) * Q

private def curvatureMatrix (d : Finset ι → Index → K) (γ : Index → JetTensor ι K)
    (i j : Index) (A : Finset ι) : TreeMatrix K :=
  (d A i • γ j A - d A j • γ i A) +
    (jetMatrixMul (γ i) (γ j) A - jetMatrixMul (γ j) (γ i) A)

omit [DecidableEq ι] in
private theorem curvature_derivative_transport (P Q : TreeMatrix K)
    (d : Finset ι → Index → K) (γ : Index → JetTensor ι K)
    (i j : Index) (A : Finset ι) :
    pullDerivative Q d A i • mixedPull P Q γ j A =
      P * (∑ r, ∑ s, (Q r i * Q s j) • (d A r • γ s A)) * Q := by
  simp only [mixedPull, pullDerivative, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul]
  simp only [Finset.sum_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    rw [mul_right_comm]

private theorem curvature_product_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (γ : Index → JetTensor ι K) (i j : Index) (A : Finset ι) :
    jetMatrixMul (mixedPull P Q γ i) (mixedPull P Q γ j) A =
      P * (∑ r, ∑ s, (Q r i * Q s j) • jetMatrixMul (γ r) (γ s) A) * Q := by
  unfold mixedPull
  rw [jetMatrixMul_sandwich P P Q Q hQP]
  congr 2
  simp only [jetMatrixMul, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := A.powerset) (t := Finset.univ)]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := A.powerset) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun B _ => by
    rw [mul_comm (Q s j)]

private theorem swap_frame_sums (Q : TreeMatrix K) (f : Index → Index → TreeMatrix K)
    (i j : Index) :
    (∑ r, ∑ s, (Q r j * Q s i) • f r s) =
      ∑ r, ∑ s, (Q r i * Q s j) • f s r := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    rw [mul_comm (Q s j)]

private theorem curvature_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (d : Finset ι → Index → K) (γ : Index → JetTensor ι K) (i j : Index) (A : Finset ι) :
    curvatureMatrix (pullDerivative Q d) (mixedPull P Q γ) i j A =
      P * (∑ r, ∑ s, (Q r i * Q s j) • curvatureMatrix d γ r s A) * Q := by
  simp only [curvatureMatrix, curvature_derivative_transport, curvature_product_transport P Q hQP]
  rw [swap_frame_sums Q (fun r s => d A r • γ s A) i j,
    swap_frame_sums Q (fun r s => jetMatrixMul (γ r) (γ s) A) i j]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]

private def curvatureColumn (d : Finset ι → Index → K) (γ : Index → JetTensor ι K)
    (i j : Index) (A : Finset ι) : TreeMatrix K :=
  Matrix.of fun a k => curvatureMatrix d γ k j A a i

private def transformedColumn (Q : TreeMatrix K) (d : Finset ι → Index → K)
    (γ : Index → JetTensor ι K) (i j : Index) (A : Finset ι) : TreeMatrix K :=
  Matrix.of fun a k => ∑ s, ∑ t, Q s j * Q t i * curvatureMatrix d γ k s A a t

private theorem curvatureColumn_transport (P Q : TreeMatrix K) (hQP : Q * P = 1)
    (d : Finset ι → Index → K) (γ : Index → JetTensor ι K) (i j : Index) (A : Finset ι) :
    Q * curvatureColumn (pullDerivative Q d) (mixedPull P Q γ) i j A =
      transformedColumn Q d γ i j A * Q := by
  ext a k
  change (Q * curvatureMatrix (pullDerivative Q d) (mixedPull P Q γ) k j A) a i = _
  rw [curvature_transport P Q hQP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  simp only [transformedColumn, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

private theorem curvatureColumn_trace (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (i j : Index) (A : Finset ι) :
    (curvatureColumn d (gammaMatrix Γ) i j A).trace = jetRicci d Γ A i j := by
  simp only [curvatureColumn, Matrix.trace, Matrix.diag, Matrix.of_apply, curvatureMatrix,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gammaMatrix,
    jetRicci, jetMatrixMul, jetD, jetMul, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := A.powerset) (t := Finset.univ),
    Finset.sum_comm (s := A.powerset) (t := Finset.univ)]

private theorem transformedColumn_trace (Q : TreeMatrix K) (d : Finset ι → Index → K)
    (Γ : Index → Index → Index → Finset ι → K) (i j : Index) (A : Finset ι) :
    (transformedColumn Q d (gammaMatrix Γ) i j A).trace = pullJet Q (jetRicci d Γ) A i j := by
  simp only [pullJet_apply, transformedColumn, Matrix.trace, Matrix.diag, Matrix.of_apply]
  simp_rw [← curvatureColumn_trace, curvatureColumn, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring

theorem jetRicci_transport (P Q : TreeMatrix K) (hQP : Q * P = 1) (hPQ : P * Q = 1)
    (d : Finset ι → Index → K) (Γ Γ' : Index → Index → Index → Finset ι → K)
    (hΓ : ∀ i A, gammaMatrix Γ' i A = P * (∑ r, Q r i • gammaMatrix Γ r A) * Q)
    (A : Finset ι) :
    jetRicci (pullDerivative Q d) Γ' A = pullJet Q (jetRicci d Γ) A := by
  ext i j
  rw [← curvatureColumn_trace, ← transformedColumn_trace]
  have he : gammaMatrix Γ' = mixedPull P Q (gammaMatrix Γ) :=
    funext fun i => funext (hΓ i)
  rw [he]
  have hc := congrArg (fun M : TreeMatrix K => P * M)
    (curvatureColumn_transport P Q hQP d (gammaMatrix Γ) i j A)
  simp only [← Matrix.mul_assoc, hPQ, Matrix.one_mul] at hc
  rw [hc, Matrix.trace_mul_cycle, hQP, Matrix.one_mul]

end QG.Scalar.Scattering
