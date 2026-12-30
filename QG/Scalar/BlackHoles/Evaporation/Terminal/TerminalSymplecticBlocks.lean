import QG.Scalar.Geometry.Normalization.PriorGaussianPureBlocks

/-! Factor an ambient terminal transport into two symmetric Weyl shears and
one invertible change of configuration coordinates on its finite support. -/

noncomputable section

open Matrix QG.Scalar.Geometry.PriorGaussian
open scoped Matrix.Norms.L2Operator

namespace QG.Scalar.Evaporation.TerminalSymplecticBlocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symplecticity in the first pairing implies the reversed pairing. -/
theorem transpose_form_reverse (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (h : Sᵀ * positionMomentumJ * S = positionMomentumJ) :
    S * positionMomentumJ * Sᵀ = positionMomentumJ := by
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := positionMomentumJ
  have hJ : J * J = -1 := positionMomentumJ_square
  have hc : (-J * Sᵀ * J) * S = 1 := by
    rw [Matrix.mul_assoc (-J) Sᵀ J, Matrix.mul_assoc, h, neg_mul, hJ, neg_neg]
  have hr : S * (-J * Sᵀ * J) = 1 := mul_eq_one_comm.1 hc
  calc
    S * J * Sᵀ = (S * (-J * Sᵀ * J)) * J := by
      symm
      calc
        _ = -(S * (J * Sᵀ) * (J * J)) := by noncomm_ring
        _ = S * J * Sᵀ := by rw [hJ, mul_neg_one, neg_neg, Matrix.mul_assoc]
    _ = J := by rw [hr, one_mul]

/-- The block factor uses the literal position-coordinate block and the
original symplectic form, with both shear coefficients symmetric. -/
theorem factor (A B C D : Matrix ι ι ℝ)
    (hA : IsUnit A) (h : (fromBlocks A B C D)ᵀ * positionMomentumJ *
      fromBlocks A B C D = positionMomentumJ) :
    let K := C * A⁻¹
    let M := A⁻¹ * B
    let G := fromBlocks A 0 0 (A⁻¹)ᵀ
    Kᵀ = K ∧ Mᵀ = M ∧
    lowerShearMatrix K * G * fromBlocks 1 M 0 1 = fromBlocks A B C D := by
  let S := fromBlocks A B C D
  let J : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := positionMomentumJ
  have hfront : Aᵀ * C = Cᵀ * A := by
    have hz := congrArg toBlocks₁₁ h
    simp only [positionMomentumJ, fromBlocks_transpose, fromBlocks_multiply,
      toBlocks_fromBlocks₁₁, mul_zero, mul_one, mul_neg, neg_mul, add_zero, zero_add] at hz
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hz)
  have hpos : Aᵀ * D = 1 + Cᵀ * B := by
    have hz := congrArg toBlocks₁₂ h
    simp only [positionMomentumJ, fromBlocks_transpose, fromBlocks_multiply,
      toBlocks_fromBlocks₁₂, mul_zero, mul_one, mul_neg, neg_mul, add_zero, zero_add] at hz
    calc
      Aᵀ * D = (-(Cᵀ * B) + Aᵀ * D) + Cᵀ * B := by abel
      _ = _ := by rw [hz]
  have hback : A * Bᵀ = B * Aᵀ := by
    have hz := congrArg toBlocks₁₁ (transpose_form_reverse S h)
    simp only [S, positionMomentumJ, fromBlocks_transpose, fromBlocks_multiply,
      toBlocks_fromBlocks₁₁, mul_zero, mul_one, mul_neg, neg_mul, add_zero, zero_add] at hz
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, add_comm] using hz)
  have hinv := A.isUnit_iff_isUnit_det.mp hA
  have hleft : A⁻¹ * A = 1 := A.nonsing_inv_mul hinv
  have hright : A * A⁻¹ = 1 := A.mul_nonsing_inv hinv
  have hleftT : (A⁻¹)ᵀ * Aᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hright
  have hrightT : Aᵀ * (A⁻¹)ᵀ = 1 := by
    simpa only [transpose_mul, transpose_one] using congrArg transpose hleft
  have hAt : IsUnit Aᵀ := IsUnit.of_mul_eq_one _ hrightT
  have hK : (C * A⁻¹)ᵀ = C * A⁻¹ := by
    rw [transpose_mul]
    apply hA.mul_right_cancel
    rw [Matrix.mul_assoc C A⁻¹ A, hleft, mul_one, Matrix.mul_assoc, ← hfront,
      ← Matrix.mul_assoc (A⁻¹)ᵀ Aᵀ C, hleftT, one_mul]
  have hM : (A⁻¹ * B)ᵀ = A⁻¹ * B := by
    rw [transpose_mul]
    apply hA.mul_left_cancel
    rw [← Matrix.mul_assoc A Bᵀ _, hback, Matrix.mul_assoc, hrightT, mul_one,
      ← Matrix.mul_assoc A A⁻¹ B, hright, one_mul]
  have hD : C * A⁻¹ * B + (A⁻¹)ᵀ = D := by
    apply hAt.mul_left_cancel
    rw [mul_add, hrightT, hpos, ← Matrix.mul_assoc Aᵀ (C * A⁻¹) B, ← hK, transpose_mul,
      ← Matrix.mul_assoc Aᵀ (A⁻¹)ᵀ Cᵀ, hrightT, one_mul, add_comm]
  refine ⟨hK, hM, ?_⟩
  simp only [lowerShearMatrix, fromBlocks_multiply, one_mul, zero_mul, mul_zero, mul_one,
    add_zero, zero_add, Matrix.mul_assoc C A⁻¹ A, hleft]
  rw [← Matrix.mul_assoc A A⁻¹ B, hright, one_mul, ← Matrix.mul_assoc C A⁻¹ B, hD]

end QG.Scalar.Evaporation.TerminalSymplecticBlocks
