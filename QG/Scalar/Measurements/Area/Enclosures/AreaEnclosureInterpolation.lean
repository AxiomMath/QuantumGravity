import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Exponential comparison for vector polynomials on separated interval nodes. -/

noncomputable section

open Finset Polynomial

namespace QG.Scalar.Laboratory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vector polynomial with coefficients indexed through degree (n). -/
def areaRadialPolynomial (n : ℕ) (c : ℕ → E) (x : ℝ) : E :=
  ∑ k ∈ range (n+1), x^k • c k

theorem areaRadialPolynomial_continuous (n : ℕ) (c : ℕ → E) :
    Continuous (areaRadialPolynomial n c) := by
  unfold areaRadialPolynomial
  fun_prop

private theorem areaRadialPolynomial_interpolate (n : ℕ) (c : ℕ → E) {v : ℕ → ℝ}
    (hv : Set.InjOn v (range (n+1))) (x : ℝ) :
    areaRadialPolynomial n c x = ∑ i ∈ range (n+1),
      ((Lagrange.basis (range (n+1)) v i).eval x) • areaRadialPolynomial n c (v i) := by
  have h (k : ℕ) (hk : k ∈ range (n+1)) :
      x^k = ∑ i ∈ range (n+1), (v i)^k * (Lagrange.basis (range (n+1)) v i).eval x := by
    have hdeg : ((X : ℝ[X])^k).degree < ↑((range (n+1)).card) := by
      rw [degree_X_pow, card_range]
      exact_mod_cast mem_range.mp hk
    have hEval := congrArg (eval x) (Lagrange.eq_interpolate hv hdeg)
    simpa only [eval_pow, eval_X, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
      using hEval
  unfold areaRadialPolynomial
  simp_rw [smul_sum, smul_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [h k hk, sum_smul]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]

private def nodeDistance (i j : ℕ) := i - j + (j - i)

private theorem nodeDistance_prod {n i : ℕ} (hi : i ≤ n) :
    ∏ j ∈ (range (n+1)).erase i, nodeDistance i j = i.factorial * (n-i).factorial := by
  have hsplit : (range (n+1)).erase i = range i ∪ Ico (i+1) (n+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range i) (Ico (i+1) (n+1)) := by
    refine disjoint_left.mpr fun j hj₁ hj₂ => ?_
    have hj₁' := mem_range.mp hj₁
    have hj₂' := (mem_Ico.mp hj₂).1
    omega
  rw [hsplit, prod_union hdisj]
  congr 1
  · rw [← prod_range_add_one_eq_factorial i, ← prod_range_reflect (fun j => j+1) i]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    unfold nodeDistance
    omega
  · rw [prod_Ico_eq_prod_range, ← prod_range_add_one_eq_factorial (n-i)]
    rw [show n+1-(i+1) = n-i by omega]
    refine prod_congr rfl fun j _ => ?_
    unfold nodeDistance
    omega

private theorem basis_eval_le {n i : ℕ} (hi : i ≤ n) {v : ℕ → ℝ} {x : ℝ}
    (hnodes : ∀ j ≤ n, |x - v j| ≤ 3)
    (hsep : ∀ j ≤ n, (nodeDistance i j : ℝ)/(2*((n : ℝ)+1)) ≤ |v i - v j|) :
    |(Lagrange.basis (range (n+1)) v i).eval x| ≤ 3*(36 : ℝ)^n := by
  let s := (range (n+1)).erase i
  let m : ℝ := (n : ℝ)+1
  have hm : 0 < m := by unfold m; positivity
  have hcard : s.card = n := by
    rw [card_erase_of_mem (by exact mem_range.mpr (Nat.lt_succ_of_le hi)), card_range]
    rfl
  have hmem : ∀ j ∈ s, j ≤ n := fun j hj => Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hj).2)
  have hnum : ∏ j ∈ s, |x-v j| ≤ (3 : ℝ)^n := by
    rw [← hcard, ← prod_const]
    exact prod_le_prod₀ (fun j _ => abs_nonneg _) fun j hj => hnodes j (hmem j hj)
  have hd : ∏ j ∈ s, (nodeDistance i j : ℝ)/(2*m) =
      ((i.factorial : ℝ)*((n-i).factorial : ℝ))/(2*m)^n := by
    rw [prod_div_distrib, prod_const, hcard, ← Nat.cast_prod, nodeDistance_prod hi, Nat.cast_mul]
  have hden : ((i.factorial : ℝ)*((n-i).factorial : ℝ))/(2*m)^n ≤ ∏ j ∈ s, |v i-v j| := by
    rw [← hd]
    exact prod_le_prod₀ (fun j _ => by positivity) fun j hj => hsep j (hmem j hj)
  have hdpos : 0 < ((i.factorial : ℝ)*((n-i).factorial : ℝ))/(2*m)^n := by positivity
  have hc : (n.choose i : ℝ)*(i.factorial : ℝ)*((n-i).factorial : ℝ) = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hExp : m^n/(n.factorial : ℝ) ≤ (3 : ℝ)^(n+1) := by
    calc
      _ ≤ Real.exp m := Real.pow_div_factorial_le_exp m hm.le n
      _ = Real.exp 1 ^ (n+1) := by rw [← Real.exp_nat_mul, mul_one, Nat.cast_add, Nat.cast_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have hChoose : (n.choose i : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n i
  calc
    _ = (∏ j ∈ s, |x-v j|) / (∏ j ∈ s, |v i-v j|) := by
      simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul,
        eval_C, eval_sub, eval_X, ← div_eq_inv_mul, prod_div_distrib, abs_div, abs_prod, s]
    _ ≤ (3 : ℝ)^n / (((i.factorial : ℝ)*((n-i).factorial : ℝ))/(2*m)^n) := by
      exact (div_le_div_of_nonneg_right hnum (hdpos.le.trans hden)).trans
        (div_le_div_of_nonneg_left (by positivity) hdpos hden)
    _ = (6 : ℝ)^n * (m^n/(n.factorial : ℝ)) * (n.choose i : ℝ) := by
      rw [div_div_eq_mul_div, mul_pow, ← hc]
      have hiPos : (0 : ℝ) < i.factorial := by positivity
      have hnPos : (0 : ℝ) < (n-i).factorial := by positivity
      have hcPos : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos hi
      field_simp
      rw [← mul_pow]
      norm_num
    _ ≤ (6 : ℝ)^n * (3 : ℝ)^(n+1) * (2 : ℝ)^n := by gcongr
    _ = 3*(36 : ℝ)^n := by rw [pow_succ, show (36 : ℝ) = 6*3*2 by norm_num, mul_pow, mul_pow]; ring

/-- Evaluation from (n+1) nodes with separation (1/[2(n+1)]).
The bound involves only the real node geometry and the original vector norms. -/
theorem areaRadialPolynomial_bound_of_nodes (n : ℕ) (c : ℕ → E) (v : ℕ → ℝ) (x B : ℝ)
    (hB : 0 ≤ B) (hNear : ∀ j ≤ n, |x-v j| ≤ 3)
    (hSep : ∀ i j : ℕ, i < j → j ≤ n →
      ((j : ℝ)-i)/(2*((n : ℝ)+1)) ≤ v j-v i)
    (hValue : ∀ j ≤ n, ‖areaRadialPolynomial n c (v j)‖ ≤ B) :
    ‖areaRadialPolynomial n c x‖ ≤ 3*(72 : ℝ)^n*B := by
  have hmono : StrictMonoOn v (range (n+1) : Set ℕ) := by
    intro i hi j hj hij
    apply sub_pos.mp
    refine (div_pos (sub_pos.mpr (show (i : ℝ) < (j : ℝ) by exact_mod_cast hij))
      (show (0 : ℝ) < 2 * ((n : ℝ)+1) by positivity)).trans_le ?_
    exact hSep i j hij (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [areaRadialPolynomial_interpolate n c hmono.injOn]
  have hbound (i : ℕ) (hi : i ∈ range (n+1)) :
      |(Lagrange.basis (range (n+1)) v i).eval x| ≤ 3*(36 : ℝ)^n := by
    refine basis_eval_le (Nat.le_of_lt_succ (mem_range.mp hi)) hNear fun j hj => ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hcast : (nodeDistance i j : ℝ) = (j : ℝ)-i := by
        simp [nodeDistance, Nat.sub_eq_zero_of_le hij.le, Nat.cast_sub hij.le]
      rw [hcast]
      exact (hSep i j hij hj).trans (by simpa only [neg_sub] using neg_le_abs (v i-v j))
    · simp [nodeDistance]
    · have hcast : (nodeDistance i j : ℝ) = (i : ℝ)-j := by
        simp [nodeDistance, Nat.sub_eq_zero_of_le hji.le, Nat.cast_sub hji.le]
      rw [hcast]
      exact (hSep j i hji (Nat.le_of_lt_succ (mem_range.mp hi))).trans (le_abs_self _)
  calc
    _ ≤ ∑ i ∈ range (n+1), ‖((Lagrange.basis (range (n+1)) v i).eval x) •
        areaRadialPolynomial n c (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (n+1), 3*(36 : ℝ)^n*B := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hbound i hi) (hValue i (Nat.le_of_lt_succ (mem_range.mp hi)))
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      have hN : (↑(n+1) : ℝ) ≤ (2 : ℝ)^n := by
        exact_mod_cast n.lt_two_pow_self
      calc
        _ ≤ (2 : ℝ)^n*(3*(36 : ℝ)^n*B) := mul_le_mul_of_nonneg_right hN (by positivity)
        _ = _ := by rw [show (72 : ℝ) = 2*36 by norm_num, mul_pow]; ring

end QG.Scalar.Laboratory
