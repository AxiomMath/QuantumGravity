import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureInterpolation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Order.Interval.Set.Infinite

/-! Uniform radial polynomial estimates from Chebyshev extremality and interpolation. -/

noncomputable section

open Finset (range mem_range)
open Polynomial Set
open scoped InnerProductSpace
open QG.Scalar.Laboratory (areaRadialPolynomial areaRadialPolynomial_continuous
  areaRadialPolynomial_bound_of_nodes)

namespace QG.Scalar.Measurements.Area.LowBlock

private theorem derivative_endpoint {p : ℝ[X]} {m : ℕ} {B : ℝ}
    (hdeg : p.natDegree ≤ m) (hB : 0 ≤ B)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, |p.eval x| ≤ B) :
    |p.derivative.eval 1| ≤ (m : ℝ)^2 * B := by
  rcases eq_or_lt_of_le hB with rfl | hB
  · have hp : p = 0 := p.eq_of_infinite_eval_eq 0
      ((Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx => by
        simpa using abs_eq_zero.mp (le_antisymm (h x hx) (abs_nonneg _)))
    simp [hp]
  let q := C B⁻¹ * p
  have hqdeg : q.degree ≤ (m : WithBot ℕ) :=
    q.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
      ((natDegree_C_mul_le _ _).trans hdeg))
  have hq : ∀ x ∈ Icc (-1 : ℝ) 1, |q.eval x| ≤ 1 := by
    intro x hx
    simp only [q, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hB)]
    exact (mul_le_mul_of_nonneg_left (h x hx) (inv_nonneg.mpr hB.le)).trans_eq
      (inv_mul_cancel₀ hB.ne')
  have hupper := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl hqdeg hq
  have hlower := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k := 1) (x := 1) le_rfl (show (-q).degree ≤ (m : WithBot ℕ) by simpa using hqdeg)
    (fun x hx => by simpa using hq x hx)
  have habs : |q.derivative.eval 1| ≤ (m : ℝ)^2 := by
    simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one, Int.cast_natCast,
      derivative_neg, eval_neg] at hupper hlower
    exact abs_le.mpr ⟨neg_le.mp hlower, hupper⟩
  simp only [q, derivative_C_mul, eval_mul, eval_C, abs_mul,
    abs_of_pos (inv_pos.mpr hB)] at habs
  rw [mul_comm B⁻¹, ← div_eq_mul_inv] at habs
  exact (div_le_iff₀ hB).mp habs

private theorem derivative_interval {p : ℝ[X]} {m : ℕ} {a b B x : ℝ}
    (hdeg : p.natDegree ≤ m) (hB : 0 ≤ B) (hab : a < b) (hx : x ∈ Icc a b)
    (h : ∀ t ∈ Icc a b, |p.eval t| ≤ B) :
    |p.derivative.eval x| ≤ (4 / (b-a)) * (m : ℝ)^2 * B := by
  let s := if x ≤ (a+b)/2 then -(b-a)/4 else (b-a)/4
  have hs : |s| = (b-a)/4 := by
    dsimp only [s]
    split_ifs with hmid
    · rw [abs_of_nonpos (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith)]
  have hmap (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : s*t+(x-s) ∈ Icc a b := by
    rcases hx with ⟨hax, hxb⟩
    rcases ht with ⟨ht₁, ht₂⟩
    dsimp only [s]
    split_ifs with hmid
    · have hm := mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr ht₂)
      have hp := mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ t+1 by linarith)
      constructor <;> nlinarith only [hm, hp, hax, hxb, hmid]
    · have hm := mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr ht₂)
      have hp := mul_nonneg (sub_nonneg.mpr hab.le) (show 0 ≤ t+1 by linarith)
      constructor <;> nlinarith only [hm, hp, hax, hxb, hmid]
  let r : ℝ[X] := C s * X + C (x-s)
  have hr : r.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    simp only [natDegree_C, max_le_iff, zero_le, and_true]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hdegree : (p.comp r).natDegree ≤ m :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hdeg hr).trans_eq (Nat.mul_one m))
  have hv := derivative_endpoint hdegree hB (fun t ht => by
    simpa only [eval_comp, r, eval_add, eval_mul, eval_C, eval_X] using h _ (hmap t ht))
  have hr₁ : r.eval 1 = x := by simp [r]
  have hrd : r.derivative = C s := by simp [r]
  rw [derivative_comp, hrd, eval_mul, eval_C, eval_comp, hr₁, abs_mul, hs] at hv
  have hba : 0 < b-a := sub_pos.mpr hab
  rw [show 4 / (b-a) * (m : ℝ)^2 * B = ((m : ℝ)^2 * B) / ((b-a)/4) by
    field_simp]
  exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hv)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def scalarPolynomial (m : ℕ) (c : ℕ → E) (v : E) : ℝ[X] :=
  ∑ j ∈ range (m+1), monomial j ⟪v, c j⟫_ℝ

private theorem scalarPolynomial_natDegree (m : ℕ) (c : ℕ → E) (v : E) :
    (scalarPolynomial m c v).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))

private theorem scalarPolynomial_coeff {m j : ℕ} (hj : j ≤ m) (c : ℕ → E) (v : E) :
    (scalarPolynomial m c v).coeff j = ⟪v, c j⟫_ℝ := by
  simp [scalarPolynomial, coeff_monomial, mem_range.mpr (Nat.lt_succ_of_le hj)]

private theorem scalarPolynomial_eval (m : ℕ) (c : ℕ → E) (v : E) (x : ℝ) :
    (scalarPolynomial m c v).eval x = ⟪v, areaRadialPolynomial m c x⟫_ℝ := by
  simp only [scalarPolynomial, areaRadialPolynomial, eval_finsetSum, eval_monomial,
    inner_sum, real_inner_smul_right, mul_comm]

private theorem norm_le_of_inner_bound {z : E} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ v : E, ‖v‖ = 1 → |⟪v,z⟫_ℝ| ≤ D) : ‖z‖ ≤ D := by
  by_cases hz : z = 0
  · simpa [hz] using hD
  have hz₀ := norm_pos_iff.mpr hz
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀), inv_mul_cancel₀ hz₀.ne']
  have hinner : ⟪‖z‖⁻¹ • z, z⟫_ℝ = ‖z‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hz₀.ne', one_mul]
  simpa only [hinner, abs_of_nonneg (norm_nonneg z)] using h _ hunit

/-- Variation on the full radial interval, including its endpoints.
The bound is uniform in the real inner-product space of the coefficients. -/
theorem radialPolynomial_variation {m : ℕ} (c : ℕ → E) {B x y : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc (1/2 : ℝ) (3/2), ‖areaRadialPolynomial m c t‖ ≤ B)
    (hx : x ∈ Icc (1/2 : ℝ) (3/2)) (hy : y ∈ Icc (1/2 : ℝ) (3/2)) :
    ‖areaRadialPolynomial m c y - areaRadialPolynomial m c x‖ ≤
      4 * (m : ℝ)^2 * B * |y-x| := by
  apply norm_le_of_inner_bound (by positivity)
  intro v hv
  let p := scalarPolynomial m c v
  have hval (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2)) : |p.eval t| ≤ B := by
    simp only [p, scalarPolynomial_eval, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm v (areaRadialPolynomial m c t)).trans
      (by rw [hv, one_mul]; exact h t ht)
  have hderiv (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2)) : ‖deriv (fun u => p.eval u) t‖ ≤
      4 * (m : ℝ)^2 * B := by
    rw [Real.norm_eq_abs, p.deriv]
    have h₀ := derivative_interval (scalarPolynomial_natDegree m c v) hB
      (by norm_num : (1/2 : ℝ) < 3/2) ht hval
    norm_num at h₀
    exact h₀
  have hvar := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => p.differentiableAt)
    hderiv (convex_Icc _ _) hx hy
  simpa only [Real.norm_eq_abs, p, scalarPolynomial_eval, inner_sub_right] using hvar

/-- The polynomial attains at least half of its radial supremum a distance
`1 / (8 (m+1)^2)` from both endpoints. -/
theorem radialPolynomial_exists_interior {m : ℕ} (c : ℕ → E) :
    ∃ x ∈ Icc ((1/2 : ℝ) + 1/(8*((m : ℝ)+1)^2)) (3/2 - 1/(8*((m : ℝ)+1)^2)),
      ∀ y ∈ Icc (1/2 : ℝ) (3/2), ‖areaRadialPolynomial m c y‖ / 2 ≤
        ‖areaRadialPolynomial m c x‖ := by
  let f := areaRadialPolynomial m c
  obtain ⟨y, hy, hyMax⟩ := (isCompact_Icc (α := ℝ)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1/2 : ℝ) ≤ 3/2))
    (areaRadialPolynomial_continuous m c).norm.continuousOn
  have hmax (t : ℝ) (ht : t ∈ Icc (1/2 : ℝ) (3/2)) : ‖f t‖ ≤ ‖f y‖ := hyMax ht
  let δ : ℝ := 1/(8*((m : ℝ)+1)^2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₀ : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  let x := max (1/2+δ) (min y (3/2-δ))
  have hx : x ∈ Icc (1/2+δ) (3/2-δ) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hxy : |x-y| ≤ δ := by
    rw [abs_le]
    constructor
    · have hp : y-δ ≤ min y (3/2-δ) := le_min (by linarith) (by linarith [hy.2])
      linarith [hp.trans (le_max_right (1/2+δ) (min y (3/2-δ)))]
    · have hp : x ≤ y+δ := max_le (by linarith [hy.1])
        ((min_le_left y (3/2-δ)).trans (by linarith))
      linarith
  have hx₀ : x ∈ Icc (1/2 : ℝ) (3/2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hv := radialPolynomial_variation c (norm_nonneg (f y)) hmax hy hx₀
  have hm : 4 * (m : ℝ)^2 * δ ≤ 1/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hv₀ : ‖f x - f y‖ ≤ ‖f y‖ / 2 := calc
    _ ≤ 4 * (m : ℝ)^2 * ‖f y‖ * δ := hv.trans (mul_le_mul_of_nonneg_left hxy (by positivity))
    _ = (4 * (m : ℝ)^2 * δ) * ‖f y‖ := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_eq (by ring)
  exact ⟨x, hx, fun t ht => by
    have hdiff : ‖f y‖ - ‖f x‖ ≤ ‖f x - f y‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    change ‖f t‖ / 2 ≤ ‖f x‖
    linarith only [hmax t ht, hdiff, hv₀]⟩

private theorem radialPolynomial_extend_to_zero {m : ℕ} (c : ℕ → E) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t ∈ Icc (1/2 : ℝ) (3/2), ‖areaRadialPolynomial m c t‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖areaRadialPolynomial m c t‖ ≤ 3*72^m*B := by
  let v (i : ℕ) : ℝ := 1/2 + (i : ℝ)/((m : ℝ)+1)
  have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
  have hv (i : ℕ) (hi : i ≤ m) : v i ∈ Icc (1/2 : ℝ) (3/2) := by
    have hi₀ : (i : ℝ) ≤ m := by exact_mod_cast hi
    have hupper : (i : ℝ)/((m : ℝ)+1) ≤ 1 := (div_le_one hm).mpr (by linarith)
    have hlower : 0 ≤ (i : ℝ)/((m : ℝ)+1) := by positivity
    exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  refine areaRadialPolynomial_bound_of_nodes m c v t B hB (fun i hi => ?_) (fun i j hij _ => ?_)
    (fun i hi => h _ (hv i hi))
  · exact abs_le.mpr ⟨by linarith [ht.1, (hv i hi).2], by linarith [ht.2, (hv i hi).1]⟩
  · have hstep : 0 ≤ (j : ℝ) - i := by exact sub_nonneg.mpr (by exact_mod_cast hij.le)
    dsimp only [v]
    rw [show 1/2+(j : ℝ)/((m : ℝ)+1)-(1/2+(i : ℝ)/((m : ℝ)+1)) =
      ((j : ℝ)-i)/((m : ℝ)+1) by ring]
    exact div_le_div_of_nonneg_left hstep hm (by linarith)

private theorem scalarPolynomial_iterate_on_unit {p : ℝ[X]} {m : ℕ} {B : ℝ}
    (hdeg : p.natDegree ≤ m) (hB : 0 ≤ B) (h : ∀ t ∈ Icc (0 : ℝ) 1, |p.eval t| ≤ B)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (4*((m : ℝ)+1)^2)^k * B := by
  induction k generalizing p B with
  | zero => simpa using h x hx
  | succ k ih =>
    have hdeg' := (natDegree_derivative_le p).trans ((Nat.sub_le _ _).trans hdeg)
    have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        |p.derivative.eval t| ≤ 4*((m : ℝ)+1)^2 * B := by
      have hv := derivative_interval hdeg hB (by norm_num : (0 : ℝ) < 1) ht h
      norm_num at hv
      refine hv.trans (mul_le_mul_of_nonneg_right ?_ hB)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Function.iterate_succ_apply]
    exact (ih hdeg' (by positivity) hderiv).trans_eq
      (by rw [pow_succ (4*((m : ℝ)+1)^2) k]; ring)

private theorem coefficient_growth_price (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    (4*((m : ℝ)+1)^2)^j * (3*72^m) ≤ Real.exp (8*((m : ℝ)+1)^2) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
  have hthree : (3 : ℝ) ≤ Real.exp 2 := calc
    _ ≤ (2 : ℝ)^2 := by norm_num
    _ ≤ Real.exp 1 ^ 2 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h72 : (72 : ℝ) ≤ Real.exp 7 := calc
    _ ≤ (2 : ℝ)^7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hm : (m : ℝ)+1 ≤ Real.exp m := Real.add_one_le_exp _
  have hbase : 4*((m : ℝ)+1)^2 ≤ Real.exp (2+2*(m : ℝ)) := calc
    _ = (2 : ℝ)^2 * ((m : ℝ)+1)^2 := by ring
    _ ≤ (Real.exp 1)^2 * (Real.exp m)^2 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp (2+2*(m : ℝ))^j * (Real.exp 2 * Real.exp 7 ^ m) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm₀ := Nat.cast_nonneg (α := ℝ) m
      have hj₀ : (j : ℝ) ≤ m := by exact_mod_cast hj
      nlinarith [mul_le_mul_of_nonneg_right hj₀ (show 0 ≤ 2+2*(m : ℝ) by positivity)]

/-- Each monomial coefficient is controlled by the radial supremum with
an explicit exponential loss independent of the coefficient space. -/
theorem radialPolynomial_coeff_norm {m j : ℕ} (hj : j ≤ m) (c : ℕ → E) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ t ∈ Icc (1/2 : ℝ) (3/2), ‖areaRadialPolynomial m c t‖ ≤ B) :
    ‖c j‖ ≤ Real.exp (8*((m : ℝ)+1)^2) * B := by
  apply norm_le_of_inner_bound (by positivity)
  intro v hv
  let p := scalarPolynomial m c v
  have hval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |p.eval t| ≤ 3*72^m*B := by
    simp only [p, scalarPolynomial_eval, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm v (areaRadialPolynomial m c t)).trans
      (by rw [hv, one_mul]; exact radialPolynomial_extend_to_zero c hB h ht)
  have hd := scalarPolynomial_iterate_on_unit (scalarPolynomial_natDegree m c v)
    (by positivity) hval j (left_mem_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j.factorial : ℝ)),
    scalarPolynomial_coeff hj] at hd
  calc
    _ ≤ (j.factorial : ℝ) * |⟪v, c j⟫_ℝ| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ j.factorial by exact_mod_cast (Nat.factorial_pos j : 1 ≤ j.factorial))
        (abs_nonneg ⟪v, c j⟫_ℝ)
    _ ≤ (4*((m : ℝ)+1)^2)^j * (3*72^m*B) := hd
    _ = ((4*((m : ℝ)+1)^2)^j * (3*72^m)) * B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (coefficient_growth_price m hj) hB

end QG.Scalar.Measurements.Area.LowBlock
