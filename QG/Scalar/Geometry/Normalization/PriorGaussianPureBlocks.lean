import QG.Scalar.Geometry.Normalization.PriorGaussianPureCovariance
import Mathlib.Data.Matrix.Block

/-! A lower label shear and a squeeze realize the quadratic form of a pure covariance. -/

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The symplectic form on column labels with position before momentum. -/
def positionMomentumJ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 1 (-1) 0

omit [Fintype ι] in
theorem positionMomentumJ_transpose : (positionMomentumJ (ι := ι))ᵀ = -positionMomentumJ := by
  simp [positionMomentumJ, fromBlocks_transpose, fromBlocks_neg]

theorem positionMomentumJ_square : (positionMomentumJ (ι := ι)) * positionMomentumJ = -1 := by
  calc
    _ = fromBlocks (-1 : Matrix ι ι ℝ) 0 0 (-1) := by simp [positionMomentumJ, fromBlocks_multiply]
    _ = -fromBlocks (1 : Matrix ι ι ℝ) 0 0 1 := by rw [fromBlocks_neg, neg_zero]
    _ = -1 := by rw [fromBlocks_one]

theorem positionMomentumJ_isUnit : IsUnit (positionMomentumJ (ι := ι)) :=
  IsUnit.of_mul_eq_one (-positionMomentumJ) (by rw [mul_neg, positionMomentumJ_square, neg_neg])

/-- A lower shear acts on momentum by adding `K` times the position. -/
def lowerShearMatrix (K : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 1 0 K 1

/-- The position map `R` is paired with its inverse on momentum when `R`
is symmetric. -/
def positionSqueezeMatrix (R : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks R 0 0 R⁻¹

theorem lowerShearMatrix_symplectic {K : Matrix ι ι ℝ} (hK : Kᵀ = K) :
    (lowerShearMatrix K)ᵀ * positionMomentumJ * lowerShearMatrix K = positionMomentumJ := by
  simp [lowerShearMatrix, positionMomentumJ, fromBlocks_transpose, fromBlocks_multiply, hK]

theorem positionSqueezeMatrix_symplectic {R : Matrix ι ι ℝ} (hRt : Rᵀ = R) (hRu : IsUnit R) :
    (positionSqueezeMatrix R)ᵀ * positionMomentumJ * positionSqueezeMatrix R = positionMomentumJ := by
  have hdet := R.isUnit_iff_isUnit_det.mp hRu
  have hRi := R.mul_nonsing_inv hdet
  have hiR := R.nonsing_inv_mul hdet
  simp [positionSqueezeMatrix, positionMomentumJ, fromBlocks_transpose, fromBlocks_multiply,
    transpose_nonsing_inv, hRt, hRi, hiR]

private theorem lowerShearMatrix_mulVec (K : Matrix ι ι ℝ) (q p : ι → ℝ) :
    lowerShearMatrix K *ᵥ Sum.elim q p = Sum.elim q (K *ᵥ q + p) := by
  rw [lowerShearMatrix, fromBlocks_mulVec]
  simp [Function.comp_def]

/-- Normalized labels are first sheared in momentum and then squeezed. -/
theorem lowerShear_then_squeeze_mulVec {R : Matrix ι ι ℝ} (hRu : IsUnit R)
    (K : Matrix ι ι ℝ) (q p : ι → ℝ) :
    (positionSqueezeMatrix R⁻¹ * lowerShearMatrix K) *ᵥ Sum.elim q p =
      Sum.elim (R⁻¹ *ᵥ q) (R *ᵥ (K *ᵥ q + p)) := by
  rw [← mulVec_mulVec, lowerShearMatrix_mulVec, positionSqueezeMatrix, fromBlocks_mulVec,
    R.nonsing_inv_nonsing_inv (R.isUnit_iff_isUnit_det.mp hRu)]
  simp [Function.comp_def]
  rfl

/-- A pure covariance has the factor `Gᵀ G` where `G` acts by a lower
shear followed by a squeeze derived from the momentum block. -/
theorem pureCovariance_momentum_factor {P : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hP : P.PosDef)
    (hPure : P * positionMomentumJ * P = positionMomentumJ) :
    let D := P.toBlocks₂₂
    let K := D⁻¹ * P.toBlocks₂₁
    let R := CFC.sqrt D
    let G := positionSqueezeMatrix R⁻¹ * lowerShearMatrix K
    D.PosDef ∧ Kᵀ = K ∧ R.PosDef ∧ P = Gᵀ * G ∧ Gᵀ * positionMomentumJ * G = positionMomentumJ := by
  let A := P.toBlocks₁₁
  let B := P.toBlocks₁₂
  let C := P.toBlocks₂₁
  let D := P.toBlocks₂₂
  let K := D⁻¹ * C
  let R := CFC.sqrt D
  let G := positionSqueezeMatrix R⁻¹ * lowerShearMatrix K
  have hBlocks : fromBlocks A B C D = P := fromBlocks_toBlocks P
  have hPt : Pᵀ = P := (conjTranspose_eq_transpose_of_trivial P).symm.trans hP.isHermitian.eq
  have hCt : Cᵀ = B := by
    change (Pᵀ).toBlocks₁₂ = P.toBlocks₁₂
    rw [hPt]
  have hD : D.PosDef := hP.submatrix Sum.inr_injective
  have hDt : Dᵀ = D := (conjTranspose_eq_transpose_of_trivial D).symm.trans hD.isHermitian.eq
  have hDu := hD.isUnit
  have hDi := D.mul_nonsing_inv (D.isUnit_iff_isUnit_det.mp hDu)
  have hEq := hPure
  rw [← hBlocks, positionMomentumJ, fromBlocks_multiply, fromBlocks_multiply] at hEq
  simp only [mul_zero, mul_one, mul_neg, zero_add, add_zero] at hEq
  have hCD : C * D = D * B := by
    have h := congrArg toBlocks₂₂ hEq
    simp only [toBlocks_fromBlocks₂₂, neg_mul] at h
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm])
  have hDA : D * A = C * C + 1 := by
    have h := congrArg toBlocks₂₁ hEq
    simp only [toBlocks_fromBlocks₂₁, neg_mul] at h
    calc
      D * A = C * C + - (-(D * A) + C * C) := by abel
      _ = C * C + 1 := by rw [h, neg_neg]
  have hDK : D * K = C := by rw [show K = D⁻¹ * C from rfl, ← Matrix.mul_assoc, hDi, one_mul]
  have hKD : K * D = B := hDu.mul_left_cancel (by rw [← Matrix.mul_assoc, hDK, hCD])
  have hKt : Kᵀ = K := by
    calc
      Kᵀ = B * D⁻¹ := by rw [show K = D⁻¹ * C from rfl, transpose_mul, transpose_nonsing_inv, hDt, hCt]
      _ = K := hDu.mul_right_cancel (by
        rw [Matrix.mul_assoc, D.nonsing_inv_mul (D.isUnit_iff_isUnit_det.mp hDu), mul_one, hKD])
  have hA : K * C + D⁻¹ = A := hDu.mul_left_cancel (by
    rw [mul_add, ← Matrix.mul_assoc, hDK, hDi, hDA])
  have hRnonneg := CFC.sqrt_nonneg D
  have hRu : IsUnit R := (CFC.isUnit_sqrt_iff D hD.posSemidef.nonneg).mpr hDu
  have hR : R.PosDef := hRnonneg.posSemidef.posDef_iff_isUnit.mpr hRu
  have hRt : Rᵀ = R := (conjTranspose_eq_transpose_of_trivial R).symm.trans hR.isHermitian.eq
  have hRsq : R * R = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hRdet := R.isUnit_iff_isUnit_det.mp hRu
  have hRi := R.mul_nonsing_inv hRdet
  have hRinvSq : R⁻¹ * R⁻¹ = D⁻¹ := by
    symm
    apply inv_eq_right_inv
    calc
      D * (R⁻¹ * R⁻¹) = R * (R * R⁻¹) * R⁻¹ := by rw [← hRsq]; noncomm_ring
      _ = 1 := by rw [hRi, mul_one, hRi]
  have hG : G = fromBlocks R⁻¹ 0 (R * K) R := by
    simp [G, lowerShearMatrix, positionSqueezeMatrix, fromBlocks_multiply,
      R.nonsing_inv_nonsing_inv hRdet]
  have hTop : K * R * R = B := by rw [Matrix.mul_assoc, hRsq, hKD]
  have hBottom : R * (R * K) = C := by rw [← Matrix.mul_assoc, hRsq, hDK]
  have hTopLeft : R⁻¹ * R⁻¹ + K * R * (R * K) = A := by
    rw [Matrix.mul_assoc K R (R * K), hBottom, hRinvSq, add_comm, hA]
  refine ⟨hD, hKt, hR, ?_, ?_⟩
  · change P = Gᵀ * G
    rw [hG, fromBlocks_transpose, fromBlocks_multiply]
    simp only [hRt, transpose_zero, transpose_mul, hKt, transpose_nonsing_inv, mul_zero,
      zero_mul, zero_add, hRsq, hTop, hBottom, hTopLeft, hBlocks]
  · change Gᵀ * positionMomentumJ * G = positionMomentumJ
    have hL := lowerShearMatrix_symplectic hKt
    have hRit : (R⁻¹)ᵀ = R⁻¹ := by rw [transpose_nonsing_inv, hRt]
    have hS := positionSqueezeMatrix_symplectic hRit (Matrix.isUnit_nonsing_inv_iff.mpr hRu)
    calc
      _ = (lowerShearMatrix K)ᵀ * ((positionSqueezeMatrix R⁻¹)ᵀ * positionMomentumJ *
          positionSqueezeMatrix R⁻¹) * lowerShearMatrix K := by
        rw [show G = positionSqueezeMatrix R⁻¹ * lowerShearMatrix K from rfl, transpose_mul]
        noncomm_ring
      _ = positionMomentumJ := by rw [hS, hL]

/-- The pure part of a covariance obeying the uncertainty inequality
is realized by the lower label shear and squeeze, leaving a positive
semidefinite classical covariance. -/
theorem covariance_lowerShear_decomposition {Q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hU : (complexify Q + Complex.I • complexify (positionMomentumJ (ι := ι))).PosSemidef) :
    let P := pureCovariance Q positionMomentumJ
    let D := P.toBlocks₂₂
    let K := D⁻¹ * P.toBlocks₂₁
    let R := CFC.sqrt D
    let G := positionSqueezeMatrix R⁻¹ * lowerShearMatrix K
    Kᵀ = K ∧ R.PosDef ∧ Gᵀ * positionMomentumJ * G = positionMomentumJ ∧ (Q - Gᵀ * G).PosSemidef := by
  have hQ := covariance_posDef_of_uncertainty positionMomentumJ_transpose positionMomentumJ_isUnit hU
  obtain ⟨hP, hPure, hResidual⟩ := pureCovariance_spec hQ positionMomentumJ_transpose positionMomentumJ_square hU
  obtain ⟨_, hK, hR, hFactor, hSymplectic⟩ := pureCovariance_momentum_factor hP hPure
  exact ⟨hK, hR, hSymplectic, hFactor ▸ hResidual⟩

end QG.Scalar.Geometry.PriorGaussian
