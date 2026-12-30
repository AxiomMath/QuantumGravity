import QG.Scalar.Measurements.Area.LowBlock.TransitionStep
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Polynomial approximation to the glue used in `Real.smoothTransition`. -/

noncomputable section

open Finset Polynomial

namespace QG.Scalar.Measurements.Area.LowBlock

def geometricPolynomial (k : ℕ) : ℝ[X] := ∑ j ∈ range k, X^j

theorem geometricPolynomial_degree (k : ℕ) : (geometricPolynomial k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_X_pow_le _).trans (mem_range.mp hj).le

theorem geometricPolynomial_eval (k : ℕ) (x : ℝ) :
    (geometricPolynomial k).eval x = ∑ j ∈ range k, x^j := by
  simp only [geometricPolynomial, eval_finsetSum, eval_pow, eval_X]

private def reciprocalPolynomial (k : ℕ) (R : ℝ) : ℝ[X] :=
  C ((R^2)⁻¹) * X * (geometricPolynomial k).comp (1-C ((R^2)⁻¹) * X^2)

private theorem reciprocalPolynomial_degree (k : ℕ) (R : ℝ) :
    (reciprocalPolynomial k R).natDegree ≤ 1+2*k := by
  have hf : (1-C ((R^2)⁻¹) * X^2 : ℝ[X]).natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  · exact natDegree_comp_le.trans ((Nat.mul_le_mul (geometricPolynomial_degree k) hf).trans_eq
      (Nat.mul_comm k 2))

private theorem reciprocalPolynomial_eval (k : ℕ) (R x : ℝ) :
    (reciprocalPolynomial k R).eval x = x/R^2 * ∑ j ∈ range k, (1-x^2/R^2)^j := by
  simp only [reciprocalPolynomial, eval_mul, eval_C, eval_X, eval_comp, eval_sub, eval_one,
    eval_pow, geometricPolynomial_eval, div_eq_mul_inv, mul_comm ((R^2)⁻¹)]

private theorem ratio_square_bounds {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    0 ≤ x^2/R^2 ∧ x^2/R^2 ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) hx 2

private theorem reciprocalPolynomial_bound (k : ℕ) {R x : ℝ} (hR : 0 < R) (hx : |x| ≤ R) :
    |(reciprocalPolynomial k R).eval x| ≤ (k : ℝ) / R := by
  obtain ⟨hu, hu'⟩ := ratio_square_bounds hR hx
  have hs : 0 ≤ ∑ j ∈ range k, (1-x^2/R^2)^j := sum_nonneg fun j _ => by positivity
  have hsum : ∑ j ∈ range k, (1-x^2/R^2)^j ≤ (k : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range k, (1 : ℝ) := sum_le_sum fun j _ =>
        pow_le_one₀ (sub_nonneg.mpr hu') (sub_le_self _ hu)
      _ = _ := by simp
  rw [reciprocalPolynomial_eval, abs_mul, abs_div, abs_of_pos (by positivity : 0 < R^2),
    abs_of_nonneg hs]
  calc
    _ ≤ R/R^2 * k := mul_le_mul (div_le_div_of_nonneg_right hx (by positivity)) hsum hs (by positivity)
    _ = _ := by field_simp

private theorem reciprocalPolynomial_pos_side (k : ℕ) {R x : ℝ} (hR : 0 < R)
    (hx : 0 < x) (hxR : x ≤ R) : 0 ≤ (reciprocalPolynomial k R).eval x := by
  have hu := (ratio_square_bounds (x := x) hR (by simpa only [abs_of_pos hx] using hxR)).2
  rw [reciprocalPolynomial_eval]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => pow_nonneg (sub_nonneg.mpr hu) _)

private theorem reciprocalPolynomial_error (k : ℕ) {R x : ℝ} (hR : 0 < R)
    (hx : 0 < x) (hxR : x ≤ R) :
    |(reciprocalPolynomial k R).eval x-x⁻¹| ≤ x⁻¹ * Real.exp (-(k : ℝ)*(x^2/R^2)) := by
  have hu := (ratio_square_bounds (x := x) hR (by simpa only [abs_of_pos hx] using hxR)).2
  let t := 1-x^2/R^2
  have he : x * (reciprocalPolynomial k R).eval x = 1-t^k := by
    have hh := geom_sum_mul_neg t k
    rw [reciprocalPolynomial_eval, ← mul_assoc, ← mul_div_assoc, ← pow_two]
    change (x^2/R^2) * (∑ j ∈ range k, t^j) = 1-t^k
    rw [mul_comm, show x^2/R^2 = 1-t by dsimp [t]; ring]
    exact hh
  have hd : (reciprocalPolynomial k R).eval x-x⁻¹ = -(x⁻¹*t^k) := by
    apply (mul_left_cancel₀ hx.ne' (b := _) (c := _))
    rw [mul_sub, he, mul_inv_cancel₀ hx.ne', mul_neg, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
    ring
  rw [hd, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx.le)
    (pow_nonneg (sub_nonneg.mpr hu) _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hx.le)
  rw [show -(k : ℝ)*(x^2/R^2) = (k : ℝ)*(-(x^2/R^2)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (Real.one_sub_le_exp_neg _) _

private def exponentialPolynomial (k : ℕ) : ℝ[X] :=
  ∑ j ∈ range k, C ((j.factorial : ℝ)⁻¹) * X^j

private theorem exponentialPolynomial_degree (k : ℕ) : (exponentialPolynomial k).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_C_mul_le _ _).trans
    ((natDegree_X_pow_le _).trans (mem_range.mp hj).le)

private theorem exponentialPolynomial_error {k : ℕ} {x : ℝ} (hx : 2*|x| ≤ k) :
    |(exponentialPolynomial k).eval x-Real.exp x| ≤ Real.exp (1+2*|x|-(k : ℝ)/2) := by
  have hx' : ‖(x : ℂ)‖ / (k.succ : ℝ) ≤ 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
    push_cast
    linarith
  have ht := Complex.exp_bound' hx'
  have ht' : |Real.exp x - ∑ j ∈ range k, x^j/(j.factorial : ℝ)| ≤
      |x|^k/(k.factorial : ℝ)*2 := by exact_mod_cast ht
  have hs := Real.pow_div_factorial_le_exp (2*|x|) (by positivity) k
  have hb : |x|^k/(k.factorial : ℝ) ≤ (1/2 : ℝ)^k * Real.exp (2*|x|) := by
    calc
      _ = (1/2 : ℝ)^k * ((2*|x|)^k/(k.factorial : ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hhalf : (1/2 : ℝ) ≤ Real.exp (-(1/2)) := by
    have hv := Real.one_sub_le_exp_neg (1/2 : ℝ)
    norm_num at hv ⊢
    exact hv
  calc
    _ = |Real.exp x - ∑ j ∈ range k, x^j/(j.factorial : ℝ)| := by
      rw [abs_sub_comm]
      simp only [exponentialPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
        div_eq_mul_inv, mul_comm]
    _ ≤ |x|^k/(k.factorial : ℝ)*2 := ht'
    _ ≤ (1/2 : ℝ)^k * Real.exp (2*|x|)*2 := mul_le_mul_of_nonneg_right hb (by norm_num)
    _ ≤ Real.exp (-(1/2))^k * Real.exp (2*|x|)*Real.exp 1 := by
      gcongr
      exact Real.exp_one_gt_two.le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

private theorem exp_neg_variation {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a)-Real.exp (-b)| ≤ |a-b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  have hsplit : Real.exp (-a)-Real.exp (-b) = Real.exp (-a)*(1-Real.exp (-(b-a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add, show -a + -(b-a) = -b by ring]
  rw [hsplit]
  have hsmall : 1-Real.exp (-(b-a)) ≤ b-a := by linarith [Real.one_sub_le_exp_neg (b-a)]
  exact (mul_le_mul_of_nonneg_left hsmall (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))

/-- `expNegInvGlue` takes values in the unit interval. -/
theorem expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  by_cases hx : x ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos hx]
  · rw [expNegInvGlue, ite_eq_right hx]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (le_of_not_ge hx)))

private theorem affine_degree (a b : ℝ) : (C a * X + C b : ℝ[X]).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private theorem glue_exp_small {R x : ℝ} (hR : 16 ≤ R) (hx : x ≤ 2/R^2) :
    expNegInvGlue x ≤ Real.exp (-8*R) := by
  calc
    _ ≤ expNegInvGlue (2/R^2) := expNegInvGlue.monotone hx
    _ ≤ _ := by
      rw [expNegInvGlue, ite_eq_right (not_le.mpr (by positivity)), inv_div]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (show 0 ≤ R by linarith) (sub_nonneg.mpr hR)])

private theorem glue_reciprocal_error {N : ℕ} (hN : 16 ≤ N) {x : ℝ}
    (hx : ((N : ℝ)^2)⁻¹ ≤ x) (hxN : x ≤ N) :
    |(reciprocalPolynomial (N^8) N).eval x-x⁻¹| ≤ Real.exp (-8*(N : ℝ)) := by
  let R : ℝ := N
  have hR : 16 ≤ R := by dsimp [R]; exact_mod_cast hN
  have hR₀ : 0 < R := by linarith
  have hx₀ : 0 < x := (by positivity : 0 < (R^2)⁻¹).trans_le hx
  have hinv : x⁻¹ ≤ R^2 := by
    simpa only [inv_inv] using inv_le_inv₀ hx₀ (by positivity : 0 < (R^2)⁻¹) |>.mpr hx
  have hscale : R^2 ≤ ((N^8 : ℕ) : ℝ)*(x^2/R^2) := by
    rw [Nat.cast_pow]
    have hv := pow_le_pow_left₀ (by positivity : 0 ≤ (R^2)⁻¹) hx 2
    calc
      R^2 = R^8 * (((R^2)⁻¹)^2/R^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hv (sq_nonneg R)) (by positivity)
  have hpoly : R^2 ≤ Real.exp (2*R) := by
    rw [show Real.exp (2*R) = Real.exp R^2 by rw [← Real.exp_nat_mul]; norm_num]
    refine pow_le_pow_left₀ hR₀.le ?_ _
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ x⁻¹ * Real.exp (-((N^8 : ℕ) : ℝ)*(x^2/R^2)) :=
      reciprocalPolynomial_error _ hR₀ hx₀ hxN
    _ ≤ Real.exp (2*R) * Real.exp (-(R^2)) := by
      refine mul_le_mul (hinv.trans hpoly) (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      linarith only [hscale]
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hR₀.le (sub_nonneg.mpr hR)])

private theorem gate_tail_price {R x δ t : ℝ} {N : ℕ} (hR : 0 < R) (hNR : R = N)
    (hδ : δ = (R^2)⁻¹) (ht : t = 1/2+(x-3*δ/2)/(4*R))
    (hsep : δ/2 ≤ |x-3*δ/2|) :
    Real.exp (-((N^16 : ℕ) : ℝ)*(2*t-1)^2) ≤ Real.exp (-(R^10/16)) := by
  apply Real.exp_le_exp.mpr
  have hs := pow_le_pow_left₀ (by rw [hδ]; positivity : 0 ≤ δ/2) hsep 2
  have hs' : (δ/2)^2/(2*R)^2 ≤ (2*t-1)^2 := by
    rw [ht, show 2*(1/2+(x-3*δ/2)/(4*R))-1 = (x-3*δ/2)/(2*R) by field_simp; ring,
      div_pow (x-3*δ/2), ← sq_abs (x-3*δ/2)]
    exact div_le_div_of_nonneg_right hs (by positivity)
  have hcalc : R^16*((δ/2)^2/(2*R)^2) = R^10/16 := by rw [hδ]; field_simp; ring
  have hs'' := mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ R^16)
  rw [hcalc] at hs''
  rw [Nat.cast_pow, ← hNR]
  linarith only [hs'']

private theorem gate_small {R x δ t : ℝ} {N : ℕ} (hR : 0 < R) (hNR : R = N)
    (hδ : δ = (R^2)⁻¹) (ht : t = 1/2+(x-3*δ/2)/(4*R)) (ht₀ : 0 ≤ t) (hx : x ≤ δ) :
    (majorityPolynomial (N^16)).eval t ≤ Real.exp (-(R^10/16)) := by
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hside : x-3*δ/2 ≤ 0 := by linarith
  refine (majorityPolynomial_low _ ht₀ ?_).trans (gate_tail_price hR hNR hδ ht ?_)
  · rw [ht]; linarith [div_nonpos_of_nonpos_of_nonneg hside (show 0 ≤ 4*R by positivity)]
  · rw [abs_of_nonpos hside]; linarith

private theorem gate_large {R x δ t : ℝ} {N : ℕ} (hR : 0 < R) (hNR : R = N)
    (hδ : δ = (R^2)⁻¹) (ht : t = 1/2+(x-3*δ/2)/(4*R)) (ht₁ : t ≤ 1) (hx : 2*δ ≤ x) :
    1-(majorityPolynomial (N^16)).eval t ≤ Real.exp (-(R^10/16)) := by
  have hδ₀ : 0 ≤ δ := by rw [hδ]; positivity
  have hside : 0 ≤ x-3*δ/2 := by linarith
  refine (majorityPolynomial_high _ ?_ ht₁).trans (gate_tail_price hR hNR hδ ht ?_)
  · rw [ht]; linarith [div_nonneg hside (show 0 ≤ 4*R by positivity)]
  · rw [abs_of_nonneg hside]; linarith

/-- The glue has a real polynomial approximation on `[-N,N]` with
polynomial degree in `N` and a uniform exponential error. -/
theorem exists_gluePolynomial {N : ℕ} (hN : 16 ≤ N) :
    ∃ p : ℝ[X], p.natDegree ≤ N^20 ∧
      ∀ x : ℝ, |x| ≤ N → |p.eval x-expNegInvGlue x| ≤ Real.exp (-4*(N : ℝ)) := by
  let R : ℝ := N
  have hR : 16 ≤ R := by dsimp [R]; exact_mod_cast hN
  have hR₀ : 0 < R := by linarith
  let δ := (R^2)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  let a := C ((4*R)⁻¹) * X + C (1/2-(3*δ/2)/(4*R))
  let g := (majorityPolynomial (N^16)).comp a
  let q := reciprocalPolynomial (N^8) R
  let e := (exponentialPolynomial (N^10)).comp (-q)
  refine ⟨g*e, ?_, ?_⟩
  · have hg : g.natDegree ≤ N^19 := by
      refine natDegree_comp_le.trans ?_
      refine (Nat.mul_le_mul (majorityPolynomial_degree _) (affine_degree _ _)).trans ?_
      rw [Nat.mul_one]
      calc
        2*N^16 ≤ N^17 := by
          rw [pow_succ N 16, Nat.mul_comm (N^16) N]
          exact Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    have hq : q.natDegree ≤ N^9 := by
      refine (reciprocalPolynomial_degree _ _).trans ?_
      have hp : 1 ≤ N^8 := Nat.one_le_pow _ _ (by omega)
      calc
        1+2*N^8 ≤ 3*N^8 := by omega
        _ ≤ N^9 := by
          rw [pow_succ N 8, Nat.mul_comm (N^8) N]
          exact Nat.mul_le_mul_right _ (by omega)
    have he : e.natDegree ≤ N^19 := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_neg]
      exact (Nat.mul_le_mul (exponentialPolynomial_degree _) hq).trans_eq (by rw [← pow_add])
    refine natDegree_mul_le.trans ((Nat.add_le_add hg he).trans ?_)
    rw [← two_mul, pow_succ N 19, Nat.mul_comm (N^19) N]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro x hx
    let t := 1/2+(x-3*δ/2)/(4*R)
    have hta : a.eval x = t := by
      simp only [a, t, eval_add, eval_mul, eval_C, eval_X, div_eq_mul_inv]
      ring
    have hx₁ := abs_le.mp hx
    have ht₀ : 0 ≤ t := by
      dsimp only [t]
      have hh : -1/2 ≤ (x-3*δ/2)/(4*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have ht₁ : t ≤ 1 := by
      dsimp only [t]
      have hh : (x-3*δ/2)/(4*R) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hgEval : g.eval x = (majorityPolynomial (N^16)).eval t := by
      simp only [g, eval_comp, hta]
    have hg := hgEval ▸ majorityPolynomial_bounds (N^16) ht₀ ht₁
    have hp : R ≤ R^8 := by simpa only [pow_one] using (pow_le_pow_right₀ (by linarith : 1 ≤ R)
      (by decide : 1 ≤ 8))
    have hPow : 256*R^8 ≤ R^10 := by
      rw [show 10 = 8+2 by decide, pow_add, mul_comm 256]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (R-16)]) (by positivity)
    have hqBound : |q.eval x| ≤ R^8 := (reciprocalPolynomial_bound (N^8) hR₀ hx).trans (by
      push_cast
      exact div_le_self (by positivity) (by linarith))
    have heErr : |e.eval x-Real.exp (-q.eval x)| ≤ Real.exp (-8*R) := by
      simp only [e, eval_comp, eval_neg]
      refine (exponentialPolynomial_error ?_).trans (Real.exp_le_exp.mpr ?_)
      · rw [abs_neg, Nat.cast_pow]
        linarith only [hqBound, hPow, show 0 ≤ R^8 by positivity]
      · rw [abs_neg, Nat.cast_pow]
        linarith only [hqBound, hPow, hp, hR]
    have hgclip : |g.eval x| ≤ 1 := (abs_of_nonneg hg.1).trans_le hg.2
    have hcost : |g.eval x * (e.eval x-Real.exp (-q.eval x))| ≤ Real.exp (-8*R) := by
      rw [abs_mul]
      exact (mul_le_mul hgclip heErr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hmain : |g.eval x * Real.exp (-q.eval x)-expNegInvGlue x| ≤ 2*Real.exp (-8*R) := by
      by_cases hsmall : x ≤ δ
      · have hgate := gate_small hR₀ (rfl : R = (N : ℝ)) rfl (rfl : t = _) ht₀ hsmall
        have hglue := glue_exp_small hR (hsmall.trans (by
          rw [div_eq_mul_inv]
          change δ ≤ 2*δ
          linarith only [hδ]))
        have hxexp : g.eval x*Real.exp (-q.eval x) ≤ Real.exp (-8*R) := calc
          _ ≤ Real.exp (-(R^10/16)) * Real.exp (R^8) := by
            rw [hgEval]
            exact mul_le_mul hgate (Real.exp_le_exp.mpr ((neg_le_abs _).trans hqBound))
              (Real.exp_nonneg _) (Real.exp_nonneg _)
          _ ≤ _ := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [hPow, hp, hR₀])
        calc
          _ ≤ g.eval x*Real.exp (-q.eval x)+expNegInvGlue x := by
            simpa only [abs_of_nonneg (mul_nonneg hg.1 (Real.exp_nonneg _)),
              abs_of_nonneg (expNegInvGlue.nonneg x)] using
                abs_sub (g.eval x*Real.exp (-q.eval x)) (expNegInvGlue x)
          _ ≤ _ := by linarith only [hxexp, hglue]
      · have hx₀ : 0 < x := hδ.trans (lt_of_not_ge hsmall)
        have herr := glue_reciprocal_error hN (le_of_not_ge hsmall) hx₁.2
        have hdiff : |Real.exp (-q.eval x)-expNegInvGlue x| ≤ Real.exp (-8*R) := by
          rw [expNegInvGlue, ite_eq_right (not_le.mpr hx₀)]
          exact (exp_neg_variation (reciprocalPolynomial_pos_side _ hR₀ hx₀ hx₁.2)
            (inv_nonneg.mpr hx₀.le)).trans herr
        have hdiscard : (1-g.eval x)*expNegInvGlue x ≤ Real.exp (-8*R) := by
          by_cases hm : x ≤ 2*δ
          · have htiny := glue_exp_small hR (by simpa only [div_eq_mul_inv] using hm)
            exact (mul_le_of_le_one_left (expNegInvGlue.nonneg x) (by linarith [hg.1])).trans htiny
          · have hgate := gate_large hR₀ (rfl : R = (N : ℝ)) rfl (rfl : t = _) ht₁ (le_of_not_ge hm)
            refine (mul_le_of_le_one_right (sub_nonneg.mpr hg.2) (expNegInvGlue_le_one x)).trans ?_
            rw [hgEval]
            exact hgate.trans (Real.exp_le_exp.mpr (by linarith only [hPow, hp, hR₀]))
        rw [show g.eval x*Real.exp (-q.eval x)-expNegInvGlue x =
          g.eval x*(Real.exp (-q.eval x)-expNegInvGlue x) -
            (1-g.eval x)*expNegInvGlue x by ring]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hg.2) (expNegInvGlue.nonneg x))]
        have hc := mul_le_mul hgclip hdiff (abs_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
        linarith only [hc, hdiscard]
    rw [eval_mul, show g.eval x*e.eval x-expNegInvGlue x =
      g.eval x*(e.eval x-Real.exp (-q.eval x))+(g.eval x*Real.exp (-q.eval x)-expNegInvGlue x) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hcost hmain).trans ?_)
    calc
      _ = 3*Real.exp (-8*R) := by ring
      _ ≤ Real.exp (4*R)*Real.exp (-8*R) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4*R)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end QG.Scalar.Measurements.Area.LowBlock
