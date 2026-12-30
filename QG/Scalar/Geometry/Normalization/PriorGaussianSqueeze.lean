import QG.Scalar.Geometry.Normalization.PriorGaussianChirp
import QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange
import QG.Scalar.Geometry.Normalization.PriorGaussianPureBlocks
import QG.Scalar.Geometry.Normalization.PriorGaussianVacuum

/-! The finite Schrödinger vector for the pure part of the prior. -/

noncomputable section

open Matrix
open scoped InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Geometry.PriorGaussian

open ScalarModel Oscillator

variable {n : ℕ}

private def matrixMap (A : Matrix (Fin n) (Fin n) ℝ) : Coord n →L[ℝ] Coord n :=
  A.toEuclideanLin.toContinuousLinearMap

private theorem matrixMap_apply (A : Matrix (Fin n) (Fin n) ℝ) (q : Coord n) (i : Fin n) :
    matrixMap A q i = (A *ᵥ q) i := rfl

private theorem matrixMap_adj (A : Matrix (Fin n) (Fin n) ℝ) :
    (matrixMap A).adjoint = matrixMap Aᵀ := by
  apply ContinuousLinearMap.ext
  intro v
  change A.toEuclideanLin.adjoint v = Aᵀ.toEuclideanLin v
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

private def matrixChange (R : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit R) : Coord n ≃L[ℝ] Coord n :=
  (LinearEquiv.ofLinearMap R.toEuclideanLin (R⁻¹).toEuclideanLin
    (by
      ext v i
      change (R *ᵥ (R⁻¹ *ᵥ v)) i = v i
      rw [mulVec_mulVec, R.mul_nonsing_inv (R.isUnit_iff_isUnit_det.mp h), one_mulVec])
    (by
      ext v i
      change (R⁻¹ *ᵥ (R *ᵥ v)) i = v i
      rw [mulVec_mulVec, R.nonsing_inv_mul (R.isUnit_iff_isUnit_det.mp h), one_mulVec])).toContinuousLinearEquiv

private theorem matrixChange_clm (R : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit R) :
    (matrixChange R h).toContinuousLinearMap = matrixMap R := rfl

private theorem matrixChange_symm (R : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit R) (v : Coord n) :
    (matrixChange R h).symm v = matrixMap R⁻¹ v := rfl

private theorem matrixMap_symmetric {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = K)
    (x y : Coord n) : ⟪matrixMap K x,y⟫_ℝ = ⟪x,matrixMap K y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, matrixMap_adj, hK]

/-- The normalized vector of the exact lower shear and squeeze, acting
in the original finite Lebesgue Schrödinger space. -/
def pureOscillator (K R : Matrix (Fin n) (Fin n) ℝ) (hR : IsUnit R) : Osc n :=
  (quadraticPhase (1/2) (matrixMap K)).symm
    ((linearChange (matrixChange R hR)).symm oscillatorVacuum)

theorem pureOscillator_norm (K R : Matrix (Fin n) (Fin n) ℝ) (hR : IsUnit R) :
    ‖pureOscillator K R hR‖ = 1 := by
  simp only [pureOscillator, LinearIsometryEquiv.norm_map, oscillatorVacuum_norm]

/-- Exact pure covariance from the two gates, at the same position and
momentum labels and without taking a finite-occupation truncation. -/
theorem pureOscillator_characteristic {K R : Matrix (Fin n) (Fin n) ℝ}
    (hK : Kᵀ = K) (hRt : Rᵀ = R) (hR : IsUnit R) (q p : Coord n) :
    let z := Sum.elim (fun i => q i) (fun i => p i)
    let G := positionSqueezeMatrix R⁻¹ * lowerShearMatrix K
    ⟪pureOscillator K R hR, weylCoord (1/2) q p (pureOscillator K R hR)⟫_ℂ =
      Complex.exp (-(z ⬝ᵥ (Gᵀ * G) *ᵥ z : ℝ) / 2) := by
  let A := matrixChange R hR
  let U := linearChange A
  let V := quadraticPhase (1/2) (matrixMap K)
  change ⟪V.symm (U.symm oscillatorVacuum), weylCoord (1/2) q p (V.symm (U.symm oscillatorVacuum))⟫_ℂ = _
  rw [← V.inner_map_map, V.apply_symm_apply, quadraticPhase_weylCoord _ _
    (matrixMap_symmetric hK), V.apply_symm_apply]
  rw [← U.inner_map_map, U.apply_symm_apply, linearChange_weylCoord, U.apply_symm_apply,
    oscillatorVacuum_characteristic, matrixChange_clm, matrixMap_adj, hRt, matrixChange_symm]
  congr 1
  have hq (i : Fin n) : matrixMap R⁻¹ q i = (R⁻¹ *ᵥ q) i := rfl
  have hp (i : Fin n) : matrixMap R (p + matrixMap K q) i = (R *ᵥ (K *ᵥ q + p)) i := by
    rw [matrixMap_apply]
    congr 2
    ext i
    simp only [PiLp.add_apply,Pi.add_apply, matrixMap_apply, add_comm]
  have hsq : ∀ v : Coord n, ‖v‖ ^ 2 = ∑ i, v i * v i := fun v => by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), PiLp.inner_apply]
    simp [pow_two]
  have hd : (Sum.elim (fun i => q i) (fun i => p i)) ⬝ᵥ
      ((positionSqueezeMatrix R⁻¹ * lowerShearMatrix K)ᵀ *
        (positionSqueezeMatrix R⁻¹ * lowerShearMatrix K)) *ᵥ
          Sum.elim (fun i => q i) (fun i => p i) =
      ‖matrixMap R⁻¹ q‖ ^ 2 + ‖matrixMap R (p + matrixMap K q)‖ ^ 2 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [lowerShear_then_squeeze_mulVec hR, dotProduct, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hsq, hq, hp]
  rw [hd]
  push_cast
  ring

end QG.Scalar.Geometry.PriorGaussian
