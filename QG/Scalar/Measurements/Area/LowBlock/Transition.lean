import QG.Scalar.Measurements.Area.LowBlock.TransitionGlue
import QG.Boson.Shear

/-! Polynomial approximation to the actual smooth dyadic step. -/

noncomputable section

open Finset Polynomial

namespace QG.Scalar.Measurements.Area.LowBlock

private theorem glue_denom_lower (x : ℝ) :
    1/9 ≤ expNegInvGlue x+expNegInvGlue (1-x) := by
  have hExp : Real.exp 2 ≤ 9 := calc
    _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ)^2 := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    _ = _ := by norm_num
  have hhalf : 1/9 ≤ expNegInvGlue (1/2) := by
    have h : expNegInvGlue (1/2) = Real.exp (-2) := by norm_num [expNegInvGlue]
    rw [h, Real.exp_neg, one_div]
    exact (inv_le_inv₀ (by positivity) (Real.exp_pos _)).mpr hExp
  by_cases hx : 1/2 ≤ x
  · exact (hhalf.trans (expNegInvGlue.monotone hx)).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · have hx' : 1/2 ≤ 1-x := by linarith
    exact (hhalf.trans (expNegInvGlue.monotone hx')).trans (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

private theorem inverse_geom_error {d : ℝ} (h₀ : 1/16 ≤ d) (h₁ : d ≤ 4) (k : ℕ) :
    |(1/4) * (geometricPolynomial k).eval (1-d/4)-d⁻¹| ≤
      16 * Real.exp (-(k : ℝ)/64) := by
  let t := 1-d/4
  have hd : 0 < d := by linarith
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have hv : d*((1/4)*(geometricPolynomial k).eval t) = 1-t^k := by
    rw [geometricPolynomial_eval, ← mul_assoc, show d*(1/4) = 1-t by dsimp [t]; ring, mul_comm]
    exact geom_sum_mul_neg t k
  have he : (1/4)*(geometricPolynomial k).eval t-d⁻¹ = -(d⁻¹*t^k) := by
    apply (mul_left_cancel₀ hd.ne' (b := _) (c := _))
    rw [mul_sub, hv, mul_inv_cancel₀ hd.ne', mul_neg, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    ring
  change |(1/4)*(geometricPolynomial k).eval t-d⁻¹| ≤ _
  rw [he, abs_neg, abs_of_nonneg (by positivity)]
  have hInv : d⁻¹ ≤ 16 := by
    have hh := (inv_le_inv₀ hd (by norm_num : (0 : ℝ) < 1/16)).mpr h₀
    norm_num at hh
    exact hh
  have ht : t^k ≤ Real.exp (-(k : ℝ)/64) := by
    rw [show -(k : ℝ)/64 = (k : ℝ)*(-(1/64)) by ring, Real.exp_nat_mul]
    refine pow_le_pow_left₀ ht₀ (?_ : t ≤ Real.exp (-(1/64))) _
    exact (show t ≤ 1-1/64 by dsimp [t]; linarith).trans (Real.one_sub_le_exp_neg _)
  exact mul_le_mul hInv ht (pow_nonneg ht₀ _) (by norm_num)

private theorem ratio_error {a d A D ε : ℝ} (hd : 0 < d) (hD : 1/16 ≤ D)
    (ha : |A-a| ≤ ε) (hdenom : |D-d| ≤ 2*ε) (hf : 0 ≤ a/d) (hf' : a/d ≤ 1) :
    |A/D-a/d| ≤ 48*ε := by
  have hD₀ : 0 < D := by linarith
  have hDinv : D⁻¹ ≤ 16 := by
    have hh := (inv_le_inv₀ hD₀ (by norm_num : (0 : ℝ) < 1/16)).mpr hD
    norm_num at hh
    exact hh
  have hh : A/D-a/d = ((A-a)+(a/d)*(d-D))/D := by
    field_simp
    ring
  have hu : |(A-a)+(a/d)*(d-D)| ≤ 3*ε := calc
    _ ≤ |A-a|+|(a/d)*(d-D)| := abs_add_le _ _
    _ ≤ ε+2*ε := by
      rw [abs_mul, abs_of_nonneg hf, abs_sub_comm d D]
      exact add_le_add ha ((mul_le_of_le_one_left (abs_nonneg _) hf').trans hdenom)
    _ = _ := by ring
  rw [hh, abs_div, abs_of_pos hD₀, div_eq_mul_inv]
  calc
    _ ≤ (3*ε)*16 := mul_le_mul hu hDinv (inv_nonneg.mpr hD₀.le)
      (by linarith [abs_nonneg (A-a)])
    _ = _ := by ring

/-- A fixed degree exponent suffices for approximation of the literal
Mathlib smooth transition at exponentially small uniform error. -/
theorem exists_smoothTransitionPolynomial {N : ℕ} (hN : 1024 ≤ N) :
    ∃ p : ℝ[X], p.natDegree ≤ N^43 ∧
      ∀ x : ℝ, |x| ≤ N → |p.eval x-Real.smoothTransition x| ≤ Real.exp (-(N : ℝ)) := by
  obtain ⟨p, hp, hpApprox⟩ := exists_gluePolynomial (N := 2*N) (by omega)
  let D := p+p.comp (1-X)
  let q := C (1/4) * (geometricPolynomial (N^2)).comp (1-C (1/4)*D)
  have hN₀ : 1024 ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨p*q, ?_, ?_⟩
  · have hp' : p.natDegree ≤ N^40 := hp.trans (by
      rw [show 40 = 2*20 by decide, pow_mul]
      exact Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)) _)
    have hreflect : (1-X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    have hcomp : (p.comp (1-X)).natDegree ≤ N^40 := natDegree_comp_le.trans
      ((Nat.mul_le_mul hp' hreflect).trans_eq (Nat.mul_one _))
    have hD : D.natDegree ≤ N^40 := (natDegree_add_le _ _).trans (max_le hp' hcomp)
    have harg : (1-C (1/4)*D).natDegree ≤ N^40 := (natDegree_sub_le _ _).trans
      (max_le (by simp) ((natDegree_C_mul_le _ _).trans hD))
    have hq : q.natDegree ≤ N^42 := (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
      ((Nat.mul_le_mul (geometricPolynomial_degree _) harg).trans_eq (by rw [← pow_add])))
    refine natDegree_mul_le.trans ((Nat.add_le_add hp' hq).trans ?_)
    calc
      _ ≤ N^42+N^42 := Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by decide)) _
      _ = 2*N^42 := by rw [two_mul]
      _ ≤ N^43 := by
        rw [pow_succ N 42, Nat.mul_comm (N^42) N]
        exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    let a := expNegInvGlue x
    let d := a+expNegInvGlue (1-x)
    let ε := Real.exp (-8*(N : ℝ))
    have hε : ε ≤ 1/64 := by
      dsimp [ε]
      rw [show -8*(N : ℝ) = -(8*(N : ℝ)) by ring, Real.exp_neg]
      rw [one_div]
      apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr
      linarith only [Real.add_one_le_exp (8*(N : ℝ)), hN₀]
    have hεeq : Real.exp (-4*((2*N : ℕ) : ℝ)) = ε := by
      dsimp only [ε]
      push_cast
      congr 1
      ring
    have hpx : |p.eval x-a| ≤ ε := by
      rw [← hεeq]
      exact hpApprox x (hx.trans (by exact_mod_cast Nat.le_mul_of_pos_left N (by decide : 0 < 2)))
    have hpx' : |p.eval (1-x)-expNegInvGlue (1-x)| ≤ ε := by
      rw [← hεeq]
      exact hpApprox (1-x) ((abs_sub _ _).trans (by push_cast; rw [abs_one]; linarith only [hx, hN₀]))
    have hDEval : D.eval x = p.eval x + p.eval (1-x) := by
      simp only [D, eval_add, eval_comp, eval_sub, eval_one, eval_X]
    have hD : |D.eval x-d| ≤ 2*ε := by
      rw [hDEval, show p.eval x+p.eval (1-x)-d =
        (p.eval x-a)+(p.eval (1-x)-expNegInvGlue (1-x)) by dsimp [d]; ring]
      exact (abs_add_le _ _).trans (by linarith only [hpx, hpx'])
    have hdlo : 1/9 ≤ d := glue_denom_lower x
    have hdhi : d ≤ 2 := by dsimp [d, a]; linarith [expNegInvGlue_le_one x, expNegInvGlue_le_one (1-x)]
    have hDlo : 1/16 ≤ D.eval x := by linarith only [hε, hdlo, (abs_le.mp hD).1]
    have hDhi : D.eval x ≤ 4 := by linarith only [hε, hdhi, (abs_le.mp hD).2]
    have hqErr : |q.eval x-(D.eval x)⁻¹| ≤ 16*ε := by
      simp only [q, eval_mul, eval_C, eval_comp, eval_sub, eval_one]
      rw [show (1 : ℝ)/4*(D.eval x) = D.eval x/4 by ring]
      refine (inverse_geom_error hDlo hDhi (N^2)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_pow]
      nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) by positivity) (show 0 ≤ (N : ℝ)-512 by linarith)]
    have hsn : Real.smoothTransition x = a/d := rfl
    have hrat := ratio_error (show 0 < d by linarith only [hdlo]) hDlo hpx hD
      (hsn ▸ Real.smoothTransition.nonneg x) (hsn ▸ Real.smoothTransition.le_one x)
    have hA : |p.eval x| ≤ 2 := by
      have hb : |a| ≤ 1 := (abs_of_nonneg (expNegInvGlue.nonneg x)).trans_le (expNegInvGlue_le_one x)
      have ht := abs_add_le (p.eval x-a) a
      rw [sub_add_cancel] at ht
      linarith only [ht, hb, hpx, hε]
    have hprod : |p.eval x*(q.eval x-(D.eval x)⁻¹)| ≤ 32*ε := by
      rw [abs_mul]
      exact (mul_le_mul hA hqErr (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    rw [eval_mul, hsn, show p.eval x*q.eval x-a/d =
      p.eval x*(q.eval x-(D.eval x)⁻¹)+(p.eval x/D.eval x-a/d) by rw [div_eq_mul_inv]; ring]
    refine (abs_add_le _ _).trans ((add_le_add hprod hrat).trans ?_)
    calc
      _ = 80*ε := by ring
      _ ≤ Real.exp (7*(N : ℝ))*ε := mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (7*(N : ℝ)), hN₀]) (Real.exp_nonneg _)
      _ = _ := by rw [show ε = _ from rfl, ← Real.exp_add]; congr 1; ring

/-- The step used by `dyadicCut` has a uniform polynomial approximation
on the entire specified interval, independently of the first scale. -/
theorem exists_dyadicCut_stepPolynomial (n : ℕ) {N : ℕ} (hN : 1024 ≤ N) :
    ∃ p : ℝ[X], p.natDegree ≤ N^86 ∧
      ∀ x : ℝ, |x| ≤ N → |p.eval x-(QG.Boson.dyadicCut n).mu x| ≤ Real.exp (-(N : ℝ)) := by
  obtain ⟨p, hp, happrox⟩ := exists_smoothTransitionPolynomial (N := 3*N) (by omega)
  let a : ℝ[X] := C 2 * X + C (-5/2)
  refine ⟨p.comp a, ?_, ?_⟩
  · have ha : a.natDegree ≤ 1 := (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
    refine natDegree_comp_le.trans ((Nat.mul_le_mul hp ha).trans ?_)
    rw [Nat.mul_one, show 86 = 2*43 by decide, pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)) _
  · intro x hx
    have hN' : 1024 ≤ (N : ℝ) := by exact_mod_cast hN
    have ha : a.eval x = 2*(x-5/4) := by
      simp only [a, eval_add, eval_mul, eval_C, eval_X]
      ring
    rw [eval_comp, ha]
    change |p.eval (2*(x-5/4))-Real.smoothTransition (2*(x-5/4))| ≤ _
    refine (happrox _ ?_).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hh := abs_sub x (5/4)
    norm_num at hh
    push_cast
    linarith only [hh, hx, hN']

theorem exists_lateShear_stepPolynomial (c : QG.ScalarModel.Constants) {N : ℕ} (hN : 1024 ≤ N) :
    ∃ p : ℝ[X], p.natDegree ≤ N^86 ∧
      ∀ x : ℝ, |x| ≤ N → |p.eval x-(QG.Boson.lateShear c).cut.mu x| ≤ Real.exp (-(N : ℝ)) := by
  rw [(QG.Boson.lateShear_spec c).1]
  exact exists_dyadicCut_stepPolynomial _ hN

end QG.Scalar.Measurements.Area.LowBlock
