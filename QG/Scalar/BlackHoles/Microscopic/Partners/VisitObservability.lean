import QG.Scalar.BlackHoles.Microscopic.Partners.VisitZeroBlock
import Mathlib.LinearAlgebra.Vandermonde

/-! A polynomial certificate for observing all returning eigenvectors. -/

noncomputable section

open Function Matrix
open scoped Classical Matrix

namespace QG.Scalar.Microscopic

variable {n : ℕ}

/-- Each row reads the same coordinate after the specified number
of successive applications. Its determinant is polynomial in the entries. -/
def visitObservation {R : Type*} [CommRing R]
    (V : Matrix (Fin n) (Fin n) R) (a : Fin n) : Matrix (Fin n) (Fin n) R :=
  of fun i j => (V ^ i.val) a j

theorem observesEigenvectors_of_det {V : Matrix (Fin n) (Fin n) ℂ} {a : Fin n}
    (h : (visitObservation V a).det ≠ 0) : observesEigenvectors V a := by
  intro z v hv hV ha
  apply hv (Matrix.eq_zero_of_mulVec_eq_zero h ?_)
  have hp (k : ℕ) : V ^ k *ᵥ v = z ^ k • v := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hV, mulVec_smul, ih, smul_smul, pow_succ, mul_comm z]
  ext i
  change (V ^ i.val *ᵥ v) a = 0
  simp [hp, ha]

theorem visitObservation_basis_det (O : Matrix (Fin n) (Fin n) ℂ)
    (hO : Oᵀ * O = 1) (a : Fin n) (ha : ∀ i, O a i ≠ 0)
    (z : Fin n → ℂ) (hz : Injective z) :
    (visitObservation (O * diagonal z * Oᵀ) a).det ≠ 0 := by
  let V := O * diagonal z * Oᵀ
  let D := diagonal z
  have hV : V * O = O * D := by simp [V, D, Matrix.mul_assoc, hO]
  have hp (k : ℕ) : V ^ k * O = O * D ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hV, ← mul_assoc, ih, mul_assoc, ← pow_succ]
  have hm : visitObservation V a * O = (vandermonde z)ᵀ * diagonal (O a) := by
    ext i j
    change (V ^ i.val * O) a j = _
    rw [hp, Matrix.diagonal_pow, Matrix.mul_diagonal]
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    change O a j * z j ^ i.val = z j ^ i.val * O a j
    exact mul_comm _ _
  have hprod : (visitObservation V a * O).det ≠ 0 := by
    rw [hm, det_mul, det_transpose, det_diagonal]
    exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hz)
      (Finset.prod_ne_zero_iff.mpr fun j _ => ha j)
  rw [det_mul] at hprod
  exact (mul_ne_zero_iff.mp hprod).1

theorem visitObservation_smul_det_ne_zero {V : Matrix (Fin n) (Fin n) ℂ} {a : Fin n}
    {c : ℂ} (hc : c ≠ 0) (h : (visitObservation V a).det ≠ 0) :
    (visitObservation (c • V) a).det ≠ 0 := by
  have hM : visitObservation (c • V) a =
      diagonal (fun i : Fin n => c ^ i.val) * visitObservation V a := by
    ext i j
    simp [visitObservation, Matrix.diagonal_mul, smul_pow, Matrix.smul_apply]
  rw [hM, det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ hc) h

end QG.Scalar.Microscopic
