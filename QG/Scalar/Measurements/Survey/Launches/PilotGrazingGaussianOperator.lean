import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPolynomialTransport
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingGaussianRiccati
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The Weyl-ordered quadratic after removal of the grazing Gaussian. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MvPolynomial QG.Scalar.Laboratory
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pilotGrazingD (Z : Matrix ι ι ℂ) (j : ι) (p : MvPolynomial ι ℂ) :=
  (-Complex.I) • pderiv j p + (∑ k, Z j k • X k) * p

def pilotGrazingQuadratic (A : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :=
  (1/2 : ℂ) • ∑ i, ∑ j, A i j • (X i * X j * p)

def pilotGrazingH₂ (A B C Z : Matrix ι ι ℂ) (p : MvPolynomial ι ℂ) :=
  pilotGrazingQuadratic A p + (∑ i, ∑ j, B i j • (X i * pilotGrazingD Z j p)) +
    (-Complex.I/2 * B.trace) • p +
    (1/2 : ℂ) • ∑ i, ∑ j, C i j • pilotGrazingD Z i (pilotGrazingD Z j p)

private abbrev Poly (ι : Type) := MvPolynomial ι ℂ

private def phaseRow (Z : Matrix ι ι ℂ) (i : ι) : Poly ι := ∑ j, Z i j • X j

private def phaseWeight (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) : Poly ι :=
  ∑ i, ∑ j, M i j • v i j

private def phaseContract (M : Matrix ι ι ℂ) (l r : ι → Poly ι) : Poly ι :=
  phaseWeight M (fun i j => l i * r j)

omit [DecidableEq ι] in
private theorem phaseWeight_add (M : Matrix ι ι ℂ) (v w : ι → ι → Poly ι) :
    phaseWeight M (fun i j => v i j + w i j) = phaseWeight M v + phaseWeight M w := by
  simp only [phaseWeight, smul_add, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem phaseWeight_neg (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) :
    phaseWeight M (fun i j => -v i j) = -phaseWeight M v := by
  simp only [phaseWeight, smul_neg, Finset.sum_neg_distrib]

omit [DecidableEq ι] in
private theorem phaseWeight_smul (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) (c : ℂ) :
    phaseWeight M (fun i j => c • v i j) = c • phaseWeight M v := by
  simp only [phaseWeight, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm (M i j) c (v i j)

omit [DecidableEq ι] in
private theorem phaseWeight_mat_smul (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) (c : ℂ) :
    phaseWeight (c • M) v = c • phaseWeight M v := by
  simp only [phaseWeight, Matrix.smul_apply, smul_assoc, Finset.smul_sum]

omit [DecidableEq ι] in
private theorem phaseWeight_mat_add (M N : Matrix ι ι ℂ) (v : ι → ι → Poly ι) :
    phaseWeight (M + N) v = phaseWeight M v + phaseWeight N v := by
  simp only [phaseWeight, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
private theorem phaseWeight_mat_neg (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) :
    phaseWeight (-M) v = -phaseWeight M v := by
  simp only [phaseWeight, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]

omit [DecidableEq ι] in
private theorem phaseWeight_transpose (M : Matrix ι ι ℂ) (v : ι → ι → Poly ι) :
    phaseWeight Mᵀ v = phaseWeight M (fun i j => v j i) := by
  simp only [phaseWeight, Matrix.transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] in
private theorem phaseContract_transpose (M : Matrix ι ι ℂ) (l r : ι → Poly ι) :
    phaseContract Mᵀ l r = phaseContract M r l := by
  unfold phaseContract
  rw [phaseWeight_transpose]
  simp only [mul_comm]

omit [DecidableEq ι] in
private theorem phaseContract_mul_right (M : Matrix ι ι ℂ) (l r : ι → Poly ι) (p : Poly ι) :
    phaseContract M l (fun j => r j * p) = phaseContract M l r * p := by
  simp only [phaseContract, phaseWeight, Finset.sum_mul, Algebra.smul_mul_assoc, mul_assoc]

omit [DecidableEq ι] in
private theorem phaseContract_row_right (M Z : Matrix ι ι ℂ) (l : ι → Poly ι) :
    phaseContract M l (phaseRow Z) = phaseContract (M * Z) l X := by
  simp only [phaseContract, phaseWeight, phaseRow, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, Algebra.mul_smul_comm, smul_smul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
private theorem phaseContract_row_left (M Z : Matrix ι ι ℂ) (r : ι → Poly ι) :
    phaseContract M (phaseRow Z) r = phaseContract (Zᵀ * M) X r := by
  calc
    phaseContract M (phaseRow Z) r = phaseContract Mᵀ r (phaseRow Z) :=
      (phaseContract_transpose M r (phaseRow Z)).symm
    _ = phaseContract (Mᵀ * Z) r X := phaseContract_row_right Mᵀ Z r
    _ = phaseContract ((Mᵀ * Z)ᵀ) X r :=
      (phaseContract_transpose (Mᵀ * Z) X r).symm
    _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]

private theorem phaseRow_pderiv (Z : Matrix ι ι ℂ) (i j : ι) :
    pderiv i (phaseRow Z j) = Z j i • (1 : Poly ι) := by
  simp only [phaseRow, map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem pilotGrazingD_twice (Z : Matrix ι ι ℂ) (i j : ι) (p : Poly ι) :
    pilotGrazingD Z i (pilotGrazingD Z j p) =
      -pderiv i (pderiv j p) +
      (-Complex.I) • (phaseRow Z j * pderiv i p) +
      (-Complex.I) • (Z j i • p) +
      (-Complex.I) • (phaseRow Z i * pderiv j p) +
      phaseRow Z i * (phaseRow Z j * p) := by
  change (-Complex.I) • pderiv i ((-Complex.I) • pderiv j p + phaseRow Z j * p) +
      phaseRow Z i * ((-Complex.I) • pderiv j p + phaseRow Z j * p) = _
  have hII : (-Complex.I) * (-Complex.I) = -1 := by simp [Complex.I_mul_I]
  simp only [map_add, Derivation.map_smul, pderiv_mul, phaseRow_pderiv, smul_add, smul_smul,
    hII, neg_one_smul, Algebra.smul_mul_assoc, one_mul, mul_add, Algebra.mul_smul_comm]
  abel

omit [DecidableEq ι] in
private theorem phaseWeight_trace (C Z : Matrix ι ι ℂ) (p : Poly ι) :
    phaseWeight C (fun i j => Z j i • p) = (Z * C).trace • p := by
  rw [Matrix.trace_mul_comm Z C]
  simp only [phaseWeight, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_smul,
    smul_smul]

omit [DecidableEq ι] in
private theorem pilotGrazingMixed (B Z : Matrix ι ι ℂ) (p : Poly ι) :
    (∑ i, ∑ j, B i j • (X i * pilotGrazingD Z j p)) =
      (-Complex.I) • phaseContract B X (fun j => pderiv j p) +
        phaseContract (B * Z) X X * p := by
  change phaseWeight B (fun i j => X i * ((-Complex.I) • pderiv j p + phaseRow Z j * p)) = _
  simp only [mul_add, Algebra.mul_smul_comm, phaseWeight_add, phaseWeight_smul]
  change (-Complex.I) • phaseContract B X (fun j => pderiv j p) +
      phaseContract B X (fun j => phaseRow Z j * p) = _
  rw [phaseContract_mul_right, phaseContract_row_right]

private theorem pilotGrazingSecond (C Z : Matrix ι ι ℂ) (hC : Cᵀ = C) (hZ : Zᵀ = Z)
    (p : Poly ι) :
    (∑ i, ∑ j, C i j • pilotGrazingD Z i (pilotGrazingD Z j p)) =
      -phaseWeight C (fun i j => pderiv i (pderiv j p)) +
      (-Complex.I) • phaseContract (Z * C) X (fun j => pderiv j p) +
      (-Complex.I) • ((Z * C).trace • p) +
      (-Complex.I) • phaseContract (Z * C) X (fun j => pderiv j p) +
      phaseContract (Z * C * Z) X X * p := by
  change phaseWeight C (fun i j => pilotGrazingD Z i (pilotGrazingD Z j p)) = _
  simp only [pilotGrazingD_twice, phaseWeight_add, phaseWeight_neg, phaseWeight_smul]
  rw [phaseWeight_trace]
  have hCross : phaseWeight C (fun i j => phaseRow Z j * pderiv i p) =
      phaseContract C (phaseRow Z) (fun j => pderiv j p) := by
    calc
      _ = phaseWeight Cᵀ (fun i j => phaseRow Z i * pderiv j p) :=
        (phaseWeight_transpose C (fun i j => phaseRow Z i * pderiv j p)).symm
      _ = _ := congrArg (fun M => phaseWeight M (fun i j => phaseRow Z i * pderiv j p)) hC
  rw [hCross]
  change -phaseWeight C (fun i j => pderiv i (pderiv j p)) +
      (-Complex.I) • phaseContract C (phaseRow Z) (fun j => pderiv j p) +
      (-Complex.I) • ((Z * C).trace • p) +
      (-Complex.I) • phaseContract C (phaseRow Z) (fun j => pderiv j p) +
      phaseContract C (phaseRow Z) (fun j => phaseRow Z j * p) = _
  simp only [phaseContract_row_left, hZ, phaseContract_mul_right, phaseContract_row_right,
    Matrix.mul_assoc]

omit [DecidableEq ι] in
private theorem pilotGrazingQuadratic_contract (A : Matrix ι ι ℂ) (p : Poly ι) :
    pilotGrazingQuadratic A p = (1/2 : ℂ) • (phaseContract A X X * p) := by
  simp only [pilotGrazingQuadratic, phaseContract, phaseWeight, Finset.sum_mul, Algebra.smul_mul_assoc]

/-- The Hessian rate cancels the quadratic polynomial terms of the conjugated operator. -/
theorem pilotGrazingGaussianOperator (A B C Z : Matrix ι ι ℂ)
    (hC : Cᵀ = C) (hZ : Zᵀ = Z) (p : MvPolynomial ι ℂ) :
    pilotGrazingH₂ A B C Z p + pilotGrazingQuadratic (grazingGaussianRate A B C Z) p =
      Complex.I • grazingPolynomialTransport ((Complex.I/2) • C)
        (-(B+Z*C)) (-(B+Z*C).trace/2) p := by
  unfold pilotGrazingH₂
  rw [pilotGrazingMixed, pilotGrazingSecond C Z hC hZ]
  simp only [pilotGrazingQuadratic_contract]
  have hRate : phaseContract (grazingGaussianRate A B C Z) X X =
      -(phaseContract A X X + phaseContract (B * Z) X X +
        phaseContract (B * Z) X X + phaseContract (Z * C * Z) X X) := by
    have hTranspose : Z * Bᵀ = (B * Z)ᵀ := by rw [Matrix.transpose_mul, hZ]
    rw [grazingGaussianRate, hTranspose]
    change phaseWeight _ (fun i j => (X i : Poly ι) * X j) = _
    simp only [phaseWeight_mat_add, phaseWeight_mat_neg,
      show phaseWeight ((B * Z)ᵀ) (fun i j => (X i : Poly ι) * X j) =
        phaseWeight (B * Z) (fun i j => (X i : Poly ι) * X j) from
          phaseContract_transpose (B * Z) X X, phaseContract]
  rw [hRate]
  change _ = Complex.I •
    (phaseWeight ((Complex.I/2) • C) (fun i j => pderiv i (pderiv j p)) +
      phaseWeight (-(B + Z * C)) (fun i j => X i * pderiv j p) +
      (-(B + Z * C).trace / 2) • p)
  have hI : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
    rw [← mul_div_assoc, Complex.I_mul_I, neg_div]
  simp only [phaseWeight_mat_smul, phaseWeight_mat_neg, phaseWeight_mat_add, phaseContract,
    Matrix.trace_add, neg_add, add_mul, neg_mul, smul_add, smul_neg, smul_smul, hI]
  module

end QG.Scalar.Measurements.Stations
