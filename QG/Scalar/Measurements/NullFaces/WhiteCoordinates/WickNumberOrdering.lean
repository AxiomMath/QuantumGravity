import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore

/-! Identification of the normal-ordered operator with the exact centered quadratic. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator

variable {n : ℕ} {hbar : ℝ}

private def whiteLetter (hbar : ℝ) (i : Fin n) : Module.End ℂ (CorePoly n) :=
  create hbar i + annihilate hbar i

private theorem wick_normal_entry (hh : 0 < hbar) (i j : Fin n) (p : CorePoly n) :
    whiteLetter hbar i (whiteLetter hbar j p) - (if i = j then p else 0) =
      create hbar i (create hbar j p) + create hbar i (annihilate hbar j p) +
      create hbar j (annihilate hbar i p) + annihilate hbar j (annihilate hbar i p) := by
  simp only [whiteLetter, LinearMap.add_apply, map_add, ladder_commutator hh i j,
    annihilate_commute i j p]
  abel

/-- For a symmetric kernel the twice-mixed convention is the exact centered
product of variance-one coordinates on the polynomial core. -/
theorem wickQuadratic_polynomial (hh : 0 < hbar) (K : WickKernel n)
    (hK : ∀ i j, K (i, j) = K (j, i)) (p : CorePoly n) :
    wickQuadratic hbar K p =
      ∑ ij, K ij • ((scale hbar : ℂ)⁻¹ ^ 2 •
        (MvPolynomial.X ij.1 * (MvPolynomial.X ij.2 * p)) -
        (if ij.1 = ij.2 then p else 0)) := by
  have hwhite (i : Fin n) (q : CorePoly n) :
      whiteLetter hbar i q = (scale hbar : ℂ)⁻¹ • (MvPolynomial.X i * q) := by
    simp only [whiteLetter, LinearMap.add_apply, create_apply, sub_add_cancel]
  have horder (ij : Fin n × Fin n) :
      (scale hbar : ℂ)⁻¹ ^ 2 • (MvPolynomial.X ij.1 * (MvPolynomial.X ij.2 * p)) -
        (if ij.1 = ij.2 then p else 0) =
      create hbar ij.1 (create hbar ij.2 p) + create hbar ij.1 (annihilate hbar ij.2 p) +
      create hbar ij.2 (annihilate hbar ij.1 p) + annihilate hbar ij.2 (annihilate hbar ij.1 p) := by
    rw [← wick_normal_entry hh, hwhite, hwhite, mul_smul_comm, smul_smul, pow_two]
  have hswap :
      (∑ ij, K ij • create hbar ij.2 (annihilate hbar ij.1 p)) =
        ∑ ij, K ij • create hbar ij.1 (annihilate hbar ij.2 p) := by
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    rintro ⟨i, j⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, hK i j]
  simp only [horder, smul_add, Finset.sum_add_distrib, hswap, wickQuadratic, wickUp,
    wickMixed, wickDown, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, two_smul]
  abel

end QG.Scalar.Laboratory
