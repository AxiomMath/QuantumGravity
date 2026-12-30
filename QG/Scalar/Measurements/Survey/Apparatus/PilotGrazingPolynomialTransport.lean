import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Weight

/-! Polynomial transport after removing the complex Gaussian factor. -/

noncomputable section

namespace QG.Scalar.Laboratory

open MvPolynomial

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem grazing_pderiv_degree {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (i : ι) : (pderiv i p).totalDegree ≤ n := by
  classical
  let F := (pderiv i : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)).toLinearMap
  change (F p).totalDegree ≤ n
  nth_rewrite 1 [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (pderiv i (monomial m (p.coeff m))).totalDegree ≤ n
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans
    ((Finsupp.degree_mono (tsub_le_self (a := m) (b := Finsupp.single i 1))).trans
      ((le_totalDegree hm).trans hp))

omit [Fintype ι] in
private theorem grazing_X_pderiv_degree {p : MvPolynomial ι ℂ} {n : ℕ}
    (hp : p.totalDegree ≤ n) (i j : ι) : (X i * pderiv j p).totalDegree ≤ n := by
  classical
  let F : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
    (Algebra.lmul ℂ (MvPolynomial ι ℂ) (X i)).comp (pderiv j).toLinearMap
  change (F p).totalDegree ≤ n
  nth_rewrite 1 [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (X i * pderiv j (monomial m (p.coeff m))).totalDegree ≤ n
  rw [pderiv_monomial]
  by_cases hj : m j = 0
  · simp [hj]
  · rw [X,monomial_mul_monomial]
    have hd : (Finsupp.single i 1 + (m - Finsupp.single j 1)).degree = m.degree := by
      have hCancel := Finsupp.sub_add_single_one_cancel hj
      have hDegree := congrArg Finsupp.degree hCancel
      simpa only [map_add,Finsupp.degree_single,add_comm] using hDegree
    exact (totalDegree_monomial_le _ _).trans (hd.trans_le ((le_totalDegree hm).trans hp))

/-- The differential operator on the polynomial factor has constant
second derivative coefficients, linear drift and a constant term.
It acts on the original real coordinate variables with complex coefficients. -/
def grazingPolynomialTransport (A B : Matrix ι ι ℂ) (d : ℂ) (p : MvPolynomial ι ℂ) :
    MvPolynomial ι ℂ :=
  (∑ i, ∑ j, A i j • pderiv i (pderiv j p)) +
    (∑ i, ∑ j, B i j • (X i * pderiv j p)) + d • p

/-- The Gaussian conjugation reduces the leading-order propagation to
one fixed finite polynomial degree. Both the off-diagonal drift and
the two derivative term preserve it. -/
theorem grazingPolynomialTransport_degree (A B : Matrix ι ι ℂ) (d : ℂ)
    {p : MvPolynomial ι ℂ} {n : ℕ} (hp : p.totalDegree ≤ n) :
    (grazingPolynomialTransport A B d p).totalDegree ≤ n := by
  have hA : (∑ i, ∑ j, A i j • pderiv i (pderiv j p)).totalDegree ≤ n := by
    apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_smul_le _ _).trans (grazing_pderiv_degree (grazing_pderiv_degree hp j) i)
  have hB : (∑ i, ∑ j, B i j • (X i * pderiv j p)).totalDegree ≤ n := by
    apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_smul_le _ _).trans (grazing_X_pderiv_degree hp i j)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le hA hB)) ((totalDegree_smul_le _ _).trans hp))

end QG.Scalar.Laboratory
