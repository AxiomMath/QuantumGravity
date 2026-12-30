import QG.Scalar.Measurements.Area.LowBlock.CartesianMonomials
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Evaluation as a finite sum on the rectangular monomial index set. -/

noncomputable section

open Finset MvPolynomial QG.ScalarModel

namespace QG.Scalar.Measurements.Area.LowBlock

private def exponent {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (u : ι → Fin (d+1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (u i : ℕ))

private theorem exponent_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (u : ι → Fin (d+1)) (i : ι) :
    exponent u i = (u i : ℕ) := rfl

private theorem exponent_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} :
    Function.Injective (exponent (ι := ι) (d := d)) := by
  intro u v h
  funext i
  exact Fin.ext (congrArg (fun s : ι →₀ ℕ => s i) h)

private theorem exists_exponent_of_support {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F : MvPolynomial ι ℝ} (hF : F.totalDegree ≤ d) {s : ι →₀ ℕ} (hs : s ∈ F.support) :
    ∃ u : ι → Fin (d+1), exponent u = s := by
  classical
  have hsum := (le_totalDegree hs).trans hF
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
  let u : ι → Fin (d+1) := fun i => ⟨s i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum)⟩
  exact ⟨u,Finsupp.ext (exponent_apply u)⟩

private theorem sum_coeff_monomial {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F : MvPolynomial ι ℝ} (hF : F.totalDegree ≤ d) :
    (∑ u : ι → Fin (d+1), monomial (exponent u) (F.coeff (exponent u))) = F := by
  classical
  ext s
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s ∈ F.support
  · obtain ⟨u,hu⟩ := exists_exponent_of_support hF hs
    rw [← hu, sum_eq_single u]
    · simp
    · intro v _ hv
      simp [show exponent v ≠ exponent u from fun he => hv (exponent_injective he)]
    · simp
  · rw [notMem_support_iff.mp hs]
    apply sum_eq_zero
    intro u _
    by_cases hu : exponent u = s
    · simp [hu, notMem_support_iff.mp hs]
    · simp [hu]

theorem exists_rectangular_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {F : MvPolynomial ι ℝ} (hF : F.totalDegree ≤ d) :
    ∃ c : (ι → Fin (d+1)) → ℝ, ∀ x : ι → ℝ,
      (∑ u, c u * ∏ i, x i ^ (u i : ℕ)) = MvPolynomial.eval x F := by
  refine ⟨fun u => F.coeff (exponent u),fun x => ?_⟩
  conv_rhs => rw [← sum_coeff_monomial hF, map_sum]
  simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), exponent_apply]

theorem exists_cartesian_expansion {d : ℕ} {F : MvPolynomial (Axis ⊕ Axis) ℝ}
    (hF : F.totalDegree ≤ d) :
    ∃ c : CartIndex d → CartIndex d → ℝ, ∀ x y : Space3,
      (∑ a, ∑ b, c a b * cartMonomial a x * cartMonomial b y) =
        MvPolynomial.eval (Sum.elim (fun i => x i) (fun i => y i)) F := by
  obtain ⟨c,hc⟩ := exists_rectangular_expansion hF
  refine ⟨fun a b => c (Sum.elim a b),fun x y => ?_⟩
  rw [← hc]
  rw [← Fintype.sum_prod_type (fun ab : CartIndex d × CartIndex d =>
    c (Sum.elim ab.1 ab.2) * cartMonomial ab.1 x * cartMonomial ab.2 y)]
  let e := (Equiv.sumArrowEquivProdArrow Axis Axis (Fin (d+1))).symm
  refine Fintype.sum_equiv e _ _ (fun ab => ?_)
  obtain ⟨a,b⟩ := ab
  simp only [e, Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr, Sum.elim_inl, Sum.elim_inr, cartMonomial]
  rw [mul_assoc]
  rfl

end QG.Scalar.Measurements.Area.LowBlock
