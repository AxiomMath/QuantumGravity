import QG.Scalar.Measurements.Area.LowBlock.Polynomial
import QG.Scalar.Measurements.Area.LowBlock.PositivePolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Polynomial tests for exact radial moment fitting. -/

noncomputable section

open Finset Polynomial Set
open QG.Scalar.Laboratory (areaRadialPolynomial)

namespace QG.Scalar.Measurements.Area.LowBlock.RadialFit

def testPolynomial {m : ℕ} (a : EuclideanSpace ℝ (Fin (m+1))) : ℝ[X] :=
  ∑ j : Fin (m+1), monomial (j : ℕ) (a j)

theorem testPolynomial_eval {m : ℕ} (a : EuclideanSpace ℝ (Fin (m+1))) (x : ℝ) :
    (testPolynomial a).eval x = ∑ j : Fin (m+1), a j * x^(j : ℕ) := by
  simp [testPolynomial, eval_finsetSum]

private theorem testPolynomial_coeff {m : ℕ} (a : EuclideanSpace ℝ (Fin (m+1))) (j : Fin (m+1)) :
    (testPolynomial a).coeff j = a j := by
  classical
  simp only [testPolynomial, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [show (i : ℕ) ≠ (j : ℕ) from fun h => hij (Fin.ext h)]
  · simp

private theorem testPolynomial_degree {m : ℕ} (a : EuclideanSpace ℝ (Fin (m+1))) :
    (testPolynomial a).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  exact fun j _ => (natDegree_monomial_le _).trans (by omega : (j : ℕ) ≤ m)

private theorem area_eval_eq {m : ℕ} {p : ℝ[X]} (hm : p.natDegree ≤ m) (x : ℝ) :
    areaRadialPolynomial m p.coeff x = p.eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hm)]
  simp only [areaRadialPolynomial, smul_eq_mul, mul_comm]

private theorem coeff_le_of_eval_bound {m : ℕ} {p : ℝ[X]} (hm : p.natDegree ≤ m)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ Icc (1/2 : ℝ) (3/2), |p.eval x| ≤ B) (j : ℕ) :
    |p.coeff j| ≤ Real.exp (8*((m : ℝ)+1)^2)*B := by
  by_cases hj : j ≤ m
  · simpa only [Real.norm_eq_abs] using radialPolynomial_coeff_norm hj p.coeff hB
      (fun x hx => by simpa only [area_eval_eq hm, Real.norm_eq_abs] using h x hx)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    positivity

private theorem coeff_le_one {m : ℕ} {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1)
    (j : Fin (m+1)) : |a j| ≤ 1 := by
  simpa only [Real.norm_eq_abs, ha] using PiLp.norm_apply_le a j

private theorem exp_growth (m : ℕ) :
    ((m : ℝ)+1)^2*(3 : ℝ)^m ≤ Real.exp (4*((m : ℝ)+1)^2) := by
  have hR : (m : ℝ)+1 ≤ Real.exp ((m : ℝ)+1) := by
    linarith [Real.add_one_le_exp ((m : ℝ)+1)]
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ (Real.exp ((m : ℝ)+1))^2*(Real.exp 2)^m := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hR _) (pow_le_pow_left₀ (by norm_num) h3 _)
      (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])

theorem testPolynomial_bound {m : ℕ} {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1)
    {x : ℝ} (hx : |x| ≤ 3) :
    |(testPolynomial a).eval x| ≤ Real.exp (4*((m : ℝ)+1)^2) := by
  rw [testPolynomial_eval]
  calc
    _ ≤ ∑ j : Fin (m+1), |a j * x^(j : ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m+1), (3 : ℝ)^m := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_pow]
      have hp := (pow_le_pow_left₀ (abs_nonneg x) hx (j : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega : (j : ℕ) ≤ m))
      exact (mul_le_of_le_one_left (by positivity) (coeff_le_one ha j)).trans hp
    _ ≤ ((m : ℝ)+1)^2*(3 : ℝ)^m := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    _ ≤ _ := exp_growth m

private theorem testPolynomial_variation {m : ℕ} {a : EuclideanSpace ℝ (Fin (m+1))}
    (ha : ‖a‖ = 1) {s t : ℝ} (hs : |s| ≤ 3) (ht : |t| ≤ 3) :
    |(testPolynomial a).eval s-(testPolynomial a).eval t| ≤
      Real.exp (4*((m : ℝ)+1)^2)*|s-t| := by
  simp only [testPolynomial_eval]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (m+1), |a j*s^(j : ℕ)-a j*t^(j : ℕ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m+1), (((m : ℝ)+1)*(3 : ℝ)^m)*|s-t| := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (coeff_le_one ha j)).trans
        ((abs_pow_sub_pow_le s t (j : ℕ)).trans ?_)
      have hj : (j : ℕ) ≤ m := by omega
      have hj' : (j : ℝ) ≤ (m : ℝ)+1 := by exact_mod_cast (show (j : ℕ) ≤ m+1 by omega)
      have hp := (pow_le_pow_left₀ (le_trans (abs_nonneg s) (le_max_left _ _))
        (max_le hs ht) ((j : ℕ)-1)).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show (j : ℕ)-1 ≤ m by omega))
      have h := mul_le_mul hj' hp (by positivity : 0 ≤ max |s| |t| ^ ((j : ℕ)-1))
        (by positivity)
      calc
        _ = ((j : ℝ)*max |s| |t| ^ ((j : ℕ)-1))*|s-t| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = (((m : ℝ)+1)^2*(3 : ℝ)^m)*|s-t| := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_growth m) (abs_nonneg _)

private def sqrtTruncation (m : ℕ) : ℕ := 65536*(m+1)^2

def fitDegree (m : ℕ) : ℕ := m*(sqrtTruncation m+1)

/-- Approximate the unit test by an even polynomial on the full positive shell,
and bound each coefficient of the polynomial in the squared radius. -/
theorem exists_test_approximation {m : ℕ} {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ fitDegree m ∧
      (∀ x ∈ Icc (1/4 : ℝ) 2,
        |Q.eval (x^2)-(testPolynomial a).eval x| ≤ Real.exp (-1000*((m : ℝ)+1)^2)) ∧
      (∀ j : ℕ, |Q.coeff j| ≤
        Real.exp (8*((fitDegree m : ℝ)+1)^2+4*((m : ℝ)+1)^2)) := by
  obtain ⟨S,hS,happ⟩ := exists_sqrtPolynomial
    (L := (1/16 : ℝ)) (U := 4) (by norm_num) (by norm_num) (sqrtTruncation m)
  let P := testPolynomial a
  let Q := P.comp S
  have hQ : Q.natDegree ≤ fitDegree m := natDegree_comp_le.trans
    (Nat.mul_le_mul (testPolynomial_degree a) hS)
  have ht (t : ℝ) (ht : t ∈ Icc (1/16 : ℝ) 4) :
      |S.eval t-Real.sqrt t| ≤ 2*Real.exp (-1024*((m : ℝ)+1)^2) := by
    have hsqrt : Real.sqrt 4 = 2 := Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2 (by norm_num)
    have hscale : -(sqrtTruncation m : ℝ)*(1/16/4) = -1024*((m : ℝ)+1)^2 := by
      simp only [sqrtTruncation, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring
    simpa only [hsqrt, hscale] using happ t ht
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hR : 1 ≤ ((m : ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have herr : 2*Real.exp (-1024*((m : ℝ)+1)^2) ≤ 1 := by
    calc
      _ ≤ Real.exp 1 * Real.exp (-1024*((m : ℝ)+1)^2) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hSval (t : ℝ) (hI : t ∈ Icc (1/16 : ℝ) 4) : |S.eval t| ≤ 3 := by
    have hsqrt : Real.sqrt t ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hI.2]⟩
    have hh := abs_add_le (S.eval t-Real.sqrt t) (Real.sqrt t)
    rw [sub_add_cancel, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
    linarith [hh, (ht t hI).trans herr]
  refine ⟨Q,hQ,?_,?_⟩
  · intro x hx
    have hI : x^2 ∈ Icc (1/16 : ℝ) 4 := ⟨by nlinarith [hx.1], by nlinarith [hx.1,hx.2]⟩
    have hx₀ : 0 ≤ x := by linarith [hx.1]
    have hsq := ht (x^2) hI
    rw [Real.sqrt_sq hx₀] at hsq
    rw [eval_comp]
    calc
      _ ≤ Real.exp (4*((m : ℝ)+1)^2)*|S.eval (x^2)-x| :=
        testPolynomial_variation ha (hSval _ hI) (by rw [abs_of_nonneg hx₀]; linarith [hx.2])
      _ ≤ Real.exp (4*((m : ℝ)+1)^2)*(2*Real.exp (-1024*((m : ℝ)+1)^2)) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_nonneg _)
      _ ≤ _ := by
        calc
          _ ≤ Real.exp (4*((m : ℝ)+1)^2)*(Real.exp 1*Real.exp (-1024*((m : ℝ)+1)^2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
              (Real.exp_nonneg _)
          _ ≤ _ := by simp only [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  · intro j
    rw [Real.exp_add]
    apply coeff_le_of_eval_bound hQ (Real.exp_nonneg _) _ j
    intro t ht
    rw [eval_comp]
    exact testPolynomial_bound ha (hSval t ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Every unit test has an interval of length `1/(8*(m+1)^2)` where the
square of its value is bounded below by an exponential in `(m+1)^2`. -/
theorem exists_test_interval {m : ℕ} {a : EuclideanSpace ℝ (Fin (m+1))} (ha : ‖a‖ = 1) :
    ∃ u v : ℝ, 1/2 ≤ u ∧ v ≤ 3/2 ∧ v-u = 1/(8*((m : ℝ)+1)^2) ∧
      ∀ x ∈ Icc u v, Real.exp (-20*((m : ℝ)+1)^2) ≤ ((testPolynomial a).eval x)^2 := by
  let P := testPolynomial a
  have hp : P.natDegree ≤ m := testPolynomial_degree a
  let r : ℝ := 1/(16*((m : ℝ)+1)^2)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨u,hu,hmax⟩ := radialPolynomial_exists_interior (m := m) P.coeff
  simp only [area_eval_eq hp, Real.norm_eq_abs] at hmax
  let B := 2*|P.eval u|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) (3/2)) : |P.eval x| ≤ B := by
    dsimp [B]
    linarith [hmax x hx]
  have hR : 1 ≤ ((m : ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hrEq : 2*r = 1/(8*((m : ℝ)+1)^2) := by
    dsimp [r]
    field_simp
    ring
  have hu' : u ∈ Icc (1/2 : ℝ) (3/2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hJ : Icc (u-r) (u+r) ⊆ Icc (1/2 : ℝ) (3/2) :=
    fun _ hx => ⟨by linarith [hu.1,hx.1], by linarith [hu.2,hx.2]⟩
  have hcoeff (j : Fin (m+1)) : |a j| ≤ Real.exp (8*((m : ℝ)+1)^2)*B := by
    simpa only [P, testPolynomial_coeff] using coeff_le_of_eval_bound hp hB hbound j
  have hnorm : ∑ j : Fin (m+1), |a j|^2 = 1 := by
    have h := congrArg (fun t : ℝ => t^2) (EuclideanSpace.norm_eq a)
    rw [ha, one_pow, Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))] at h
    simpa only [Real.norm_eq_abs] using h.symm
  have hB₂ : Real.exp (-17*((m : ℝ)+1)^2) ≤ B^2 := by
    have h := calc
      1 = ∑ j : Fin (m+1), |a j|^2 := hnorm.symm
      _ ≤ ∑ _j : Fin (m+1), (Real.exp (8*((m : ℝ)+1)^2)*B)^2 :=
        sum_le_sum (fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hcoeff j) 2)
      _ = ((m : ℝ)+1)*Real.exp (16*((m : ℝ)+1)^2)*B^2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
          mul_pow, ← Real.exp_nat_mul]
        push_cast
        ring
      _ ≤ Real.exp (17*((m : ℝ)+1)^2)*B^2 := by
        rw [show 17*((m : ℝ)+1)^2 = ((m : ℝ)+1)^2+16*((m : ℝ)+1)^2 by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by nlinarith [Real.add_one_le_exp (((m : ℝ)+1)^2), Nat.cast_nonneg (α := ℝ) m])
          (Real.exp_nonneg _)) (sq_nonneg _)
    rw [show -17*((m : ℝ)+1)^2 = -(17*((m : ℝ)+1)^2) by ring, Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)
  refine ⟨u-r,u+r,by linarith [hu.1],by linarith [hu.2],by linarith,fun x hx => ?_⟩
  have hv := radialPolynomial_variation (m := m) P.coeff hB
    (fun z hz => by simpa only [area_eval_eq hp, Real.norm_eq_abs] using hbound z hz) hu' (hJ hx)
  simp only [area_eval_eq hp, Real.norm_eq_abs] at hv
  have hdist : |x-u| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmr : 4*(m : ℝ)^2*r ≤ 1/4 := by
    dsimp [r]
    rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have hdiff : |P.eval x-P.eval u| ≤ B/4 := calc
    _ ≤ 4*(m : ℝ)^2*B*|x-u| := hv
    _ ≤ 4*(m : ℝ)^2*B*r := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ _ := by
      rw [show 4*(m : ℝ)^2*B*r = (4*(m : ℝ)^2*r)*B by ring,
        show B/4 = (1/4)*B by ring]
      exact mul_le_mul_of_nonneg_right hmr hB
  have hB' : B/4 ≤ |P.eval x| := by
    have h := abs_add_le (P.eval u-P.eval x) (P.eval x)
    rw [sub_add_cancel, abs_sub_comm] at h
    dsimp [B] at hdiff ⊢
    linarith
  have h16 : (16 : ℝ) ≤ Real.exp (3*((m : ℝ)+1)^2) := by
    have h2 := Real.exp_one_gt_d9
    have h3 : (16 : ℝ) ≤ Real.exp 3 := by
      have h1 : (13/5 : ℝ) ≤ Real.exp 1 := by linarith
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 13/5 by norm_num) h1 3
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      linarith
    exact h3.trans (Real.exp_le_exp.mpr (by linarith))
  have he : 16*Real.exp (-20*((m : ℝ)+1)^2) ≤ Real.exp (-17*((m : ℝ)+1)^2) := by
    calc
      _ ≤ Real.exp (3*((m : ℝ)+1)^2)*Real.exp (-20*((m : ℝ)+1)^2) :=
        mul_le_mul_of_nonneg_right h16 (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine le_trans ?_ (by simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hB' 2)
  rw [div_pow]
  rw [show (4 : ℝ)^2 = 16 by norm_num]
  exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using he.trans hB₂)

end QG.Scalar.Measurements.Area.LowBlock.RadialFit
