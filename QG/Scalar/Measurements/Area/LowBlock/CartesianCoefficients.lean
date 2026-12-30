import QG.Scalar.Measurements.Area.LowBlock.CartesianExpansion
import QG.Scalar.Measurements.Area.LowBlock.Polynomial
import Mathlib.Logic.Equiv.Fin.Basic

/-! Coefficient bounds on a Cartesian box by one-variable interpolation. -/

noncomputable section

open Finset Polynomial QG.ScalarModel Set
open QG.Scalar.Laboratory (areaRadialPolynomial)

namespace QG.Scalar.Measurements.Area.LowBlock

private theorem one_variable_coefficient {d : ℕ} (c : Fin (d+1) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc (1/2 : ℝ) (3/2), |∑ k : Fin (d+1), c k * t^(k : ℕ)| ≤ B)
    (k : Fin (d+1)) :
    |c k| ≤ Real.exp (8*((d : ℝ)+1)^2)*B := by
  classical
  let p : ℝ[X] := ∑ i : Fin (d+1), monomial (i : ℕ) (c i)
  have hdeg : p.natDegree ≤ d := natDegree_sum_le_of_forall_le univ _
    (fun i _ => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt))
  have hcoeff : p.coeff k = c k := by
    simp only [p, finsetSum_coeff, coeff_monomial]
    rw [sum_eq_single k]
    · simp
    · intro i _ hik
      simp [show (i : ℕ) ≠ (k : ℕ) from fun h => hik (Fin.ext h)]
    · simp
  have heval (t : ℝ) : areaRadialPolynomial d p.coeff t = p.eval t := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp only [areaRadialPolynomial, smul_eq_mul, mul_comm]
  have hco := radialPolynomial_coeff_norm (Nat.le_of_lt_succ k.isLt) p.coeff hB (fun t ht => by
    rw [heval, Real.norm_eq_abs]
    simpa only [p, eval_finsetSum, eval_monomial] using h t ht)
  simpa only [hcoeff, Real.norm_eq_abs] using hco

private theorem rectangular_coefficient_fin (n : ℕ) {d : ℕ}
    (c : (Fin n → Fin (d+1)) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) →
      |∑ a, c a * ∏ i, x i ^ (a i : ℕ)| ≤ B) (a : Fin n → Fin (d+1)) :
    |c a| ≤ Real.exp ((n : ℝ)*(8*((d : ℝ)+1)^2))*B := by
  induction n generalizing B with
  | zero =>
    have h' := h Fin.elim0 (fun i => i.elim0)
    simp only [Finset.univ_eq_empty] at h'
    rw [sum_eq_single a (fun u _ hu => (hu (Subsingleton.elim _ _)).elim)
      (fun ha => (ha (mem_univ _)).elim)] at h'
    simpa using h'
  | succ n ih =>
    let c' (q : Fin n → Fin (d+1)) := c (Fin.cons (a 0) q)
    have h' (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) :
        |∑ u, c' u * ∏ i, x i ^ (u i : ℕ)| ≤ Real.exp (8*((d : ℝ)+1)^2)*B := by
      let v (k : Fin (d+1)) := ∑ u, c (Fin.cons k u) * ∏ i, x i ^ (u i : ℕ)
      apply one_variable_coefficient v hB _ (a 0)
      intro t ht
      have hh := h (Fin.cons t x) (fun i => Fin.cases (by simpa using ht) (fun i => by simpa using hx i) i)
      have hsum :
          (∑ k : Fin (d+1), v k * t^(k : ℕ)) =
          ∑ u : Fin (n+1) → Fin (d+1), c u * ∏ i, (Fin.cons t x) i ^ (u i : ℕ) := by
        simp only [v, sum_mul]
        rw [← Fintype.sum_prod_type (fun ku : Fin (d+1) × (Fin n → Fin (d+1)) =>
          (c (Fin.cons ku.1 ku.2) * ∏ i, x i ^ (ku.2 i : ℕ))*t^(ku.1 : ℕ))]
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Fin (d+1))) _ _ ?_
        intro u
        rw [Fin.prod_univ_succ]
        change (c (Fin.cons u.1 u.2) * ∏ i, x i ^ (u.2 i : ℕ))*t^(u.1 : ℕ) =
          c (Fin.cons u.1 u.2) * (t^(u.1 : ℕ)*∏ i, x i ^ (u.2 i : ℕ))
        ring
      rwa [hsum]
    have hrec := ih c' (mul_nonneg (Real.exp_nonneg _) hB) h' (Fin.tail a)
    change |c (Fin.cons (a 0) (Fin.tail a))| ≤ _ at hrec
    rw [Fin.cons_self_tail, ← mul_assoc, ← Real.exp_add] at hrec
    rw [show ((n+1 : ℕ) : ℝ)*(8*((d : ℝ)+1)^2) =
      (n : ℝ)*(8*((d : ℝ)+1)^2)+8*((d : ℝ)+1)^2 by push_cast; ring]
    exact hrec

private theorem rectangular_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (c : (ι → Fin (d+1)) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : ι → ℝ, (∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) →
      |∑ a, c a * ∏ i, x i ^ (a i : ℕ)| ≤ B) (a : ι → Fin (d+1)) :
    |c a| ≤ Real.exp ((Fintype.card ι : ℝ)*(8*((d : ℝ)+1)^2))*B := by
  classical
  let e := Fintype.equivFin ι
  let E := Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => Fin (d+1)) e
  let c' (u : Fin (Fintype.card ι) → Fin (d+1)) := c (E.symm u)
  have h' (x : Fin (Fintype.card ι) → ℝ) (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) :
      |∑ u, c' u * ∏ i, x i ^ (u i : ℕ)| ≤ B := by
    have hs := h (fun i => x (e i)) (fun i => hx (e i))
    have heq :
        (∑ u, c' u * ∏ i, x i ^ (u i : ℕ)) =
          ∑ a : ι → Fin (d+1), c a * ∏ i, x (e i) ^ (a i : ℕ) := by
      refine Fintype.sum_equiv E.symm _ _ ?_
      intro u
      unfold c'
      congr 1
      refine Fintype.prod_equiv e.symm _ _ ?_
      intro i
      simp [E]
    rwa [heq]
  simpa only [c', Equiv.symm_apply_apply] using
    rectangular_coefficient_fin (Fintype.card ι) c' hB h' (E a)

/-- Each Cartesian coefficient costs at most six applications of the
one-variable interpolation loss. -/
theorem cartesian_expansion_coeff_bound {d : ℕ} (c : CartIndex d → CartIndex d → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x y : Space3, (∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) →
      (∀ i, y i ∈ Icc (1/2 : ℝ) (3/2)) →
      |∑ a, ∑ b, c a b * cartMonomial a x * cartMonomial b y| ≤ B)
    (a b : CartIndex d) :
    |c a b| ≤ Real.exp (48*((d : ℝ)+1)^2)*B := by
  classical
  let E := Equiv.sumArrowEquivProdArrow Axis Axis (Fin (d+1))
  let c' (u : Axis ⊕ Axis → Fin (d+1)) := c (E u).1 (E u).2
  have h' (x : Axis ⊕ Axis → ℝ) (hx : ∀ i, x i ∈ Icc (1/2 : ℝ) (3/2)) :
      |∑ u, c' u * ∏ i, x i ^ (u i : ℕ)| ≤ B := by
    have hs := h (WithLp.toLp 2 (fun i => x (.inl i)))
      (WithLp.toLp 2 (fun i => x (.inr i))) (fun i => hx (.inl i)) (fun i => hx (.inr i))
    rw [← Fintype.sum_prod_type (fun ab : CartIndex d × CartIndex d =>
      c ab.1 ab.2 * cartMonomial ab.1 (WithLp.toLp 2 (fun i => x (.inl i))) *
        cartMonomial ab.2 (WithLp.toLp 2 (fun i => x (.inr i))))] at hs
    have heq :
        (∑ u, c' u * ∏ i, x i ^ (u i : ℕ)) =
          ∑ ab : CartIndex d × CartIndex d, c ab.1 ab.2 *
            cartMonomial ab.1 (WithLp.toLp 2 (fun i => x (.inl i))) *
            cartMonomial ab.2 (WithLp.toLp 2 (fun i => x (.inr i))) := by
      refine Fintype.sum_equiv E _ _ ?_
      intro u
      simp only [c', cartMonomial, Fintype.prod_sum_type, E,
        Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
        mul_assoc]
    rw [heq]
    exact hs
  have hb := rectangular_coefficient c' hB h' (E.symm (a,b))
  simp only [c', Equiv.apply_symm_apply, Fintype.card_sum, Axis, Fintype.card_fin] at hb
  norm_num at hb
  convert hb using 3
  ring

end QG.Scalar.Measurements.Area.LowBlock
