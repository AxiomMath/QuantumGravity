import QG.Scalar.Measurements.NullFaces.Charts.FacePolarBackSubstitution

/-! The product expression for the connection in the reconstructed polar master equation. -/

noncomputable section

open Matrix
open QG.ScalarModel.Null (Block2)
open scoped Matrix

namespace QG.Scalar.Laboratory

set_option autoImplicit false

theorem seedMaster_connectionProduct
    {M B B₁ Bu Br J S D₁ P Pu Pr O Ou Or C₁ X : Block2} {d : ℝ}
    (hM : IsUnit M.det)
    (hO : O = 1+B*P) (hOO : Oᵀ*O = 1)
    (hMP : M*P = Bᵀ*O+Bᵀ*O) (hMtP : Mᵀ*P = -(Bᵀ+Bᵀ))
    (hOu : Ou = Bu*P+B*Pu) (hOr : Or = Br*P+B*Pr)
    (hBr : Br = B₁-B*J)
    (hC : C₁ = M*D₁-Buᵀ-Buᵀ+d • (B₁ᵀ+B₁ᵀ)-
      (D₁*B-S)ᵀ*Bᵀ-(D₁*B-S)ᵀ*Bᵀ)
    (hX : M*X = C₁)
    (hFirst : M*(Pu-d • Pr+S*P+d • (J*P))+Bᵀ*(d • (Or+Or)-(Ou+Ou))+C₁-M*D₁*O = 0) :
    Oᵀ*(Ou-d • Or) = B*D₁-(B*D₁)ᵀ+((B*X)ᵀ-B*X) := by
  let A := Oᵀ*(Ou-d • Or)
  let Q := Pu-d • Pr+S*P+d • (J*P)
  have hOA : O*A = Ou-d • Or := by
    rw [show O*A = (O*Oᵀ)*(Ou-d • Or) by simp only [A, mul_assoc],
      mul_eq_one_comm.mp hOO, one_mul]
  have hDerivative : Bᵀ*(d • (Or+Or)-(Ou+Ou)) = -(M*P*A) := by
    rw [hMP, add_mul, mul_assoc Bᵀ O A, hOA]
    simp only [mul_sub, mul_smul_comm, mul_add, smul_add]
    abel
  have hQ : Q = P*A-X+D₁*O := by
    apply Matrix.mul_right_injective_of_inv M⁻¹ M (nonsing_inv_mul _ hM)
    apply sub_eq_zero.mp
    calc
      _ = M*Q+Bᵀ*(d • (Or+Or)-(Ou+Ou))+C₁-M*D₁*O := by
        rw [hDerivative, ← hX]
        noncomm_ring
      _ = 0 := hFirst
  have hA : A = (Bu-d • B₁-B*S)*P-B*X+B*D₁*O := by
    calc
      A = O*A-B*(P*A) := by rw [hO]; noncomm_ring
      _ = (Bu-d • B₁-B*S)*P+B*Q-B*(P*A) := by
        rw [hOA, hOu, hOr, hBr]
        simp only [Q, sub_mul, mul_sub, mul_add, smul_add, smul_sub, smul_mul_assoc,
          mul_smul_comm, mul_assoc]
        abel
      _ = _ := by rw [hQ]; noncomm_ring
  have hCTranspose : C₁ᵀ*P =
      -((2 : ℝ) • ((Bu-d • B₁-B*S)*P+B*D₁*(B*P)+(B*D₁)ᵀ)) := by
    rw [hC]
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_smul, transpose_transpose,
      sub_mul, add_mul, smul_mul_assoc, mul_assoc, hMtP, mul_neg, mul_add,
      smul_add, smul_sub, two_smul]
    abel
  have hXTranspose : C₁ᵀ*P = -((2 : ℝ) • (B*X)ᵀ) := by
    rw [← hX, transpose_mul, mul_assoc, hMtP, mul_neg, mul_add, transpose_mul, two_smul]
  have hProduct : (Bu-d • B₁-B*S)*P+B*D₁*(B*P)+(B*D₁)ᵀ = (B*X)ᵀ :=
    (smul_right_inj (by norm_num : (2 : ℝ) ≠ 0)).mp
      (neg_injective (hCTranspose.symm.trans hXTranspose))
  calc
    A = (Bu-d • B₁-B*S)*P-B*X+B*D₁*O := hA
    _ = B*D₁+((Bu-d • B₁-B*S)*P+B*D₁*(B*P)+(B*D₁)ᵀ)-(B*D₁)ᵀ-B*X := by
      rw [hO]
      noncomm_ring
    _ = _ := by rw [hProduct]; abel

end QG.Scalar.Laboratory
