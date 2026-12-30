import QG.Scalar.Scattering.Collision.Generators.SolvedChargeLogMoments

/-! Relative logarithmic derivative bounds for the positive solved charge. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private chargeResolventMoment from QG.Scalar.Scattering.Collision.Generators.SolvedChargeMoments
open private chargeLogMoment contDiff_chargeLogMoment chargeLogMoment_nonneg
  exists_bound_iteratedDeriv_chargeLogMoment from QG.Scalar.Scattering.Collision.Generators.SolvedChargeLogMoments

private theorem exists_bound_iteratedDeriv_inv_of_relative
    (F : ℝ → ℝ) (hpos : ∀ x, 0 < F x) (hs : ∀ n : ℕ, ContDiff ℝ n F)
    (hb : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv n F x| ≤ C * F x)
    (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ x, |iteratedDeriv n (fun y => (F y)⁻¹) x| ≤ B * (F x)⁻¹ := by
  let G (y : ℝ) := (F y)⁻¹
  change ∃ B ≥ (0 : ℝ), ∀ x, |iteratedDeriv n G x| ≤ B * G x
  have hg (k : ℕ) : ContDiff ℝ k G := (hs k).inv fun x => (hpos x).ne'
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨1, zero_le_one, fun x => by simp [abs_of_pos (inv_pos.mpr (hpos x)), G]⟩
    have hlocal (i : Fin n) := ih i i.isLt
    choose B hB hBx using hlocal
    choose C hC hCx using hb
    let E (i : Fin n) : ℝ := (n.choose i : ℝ) * B i * C (n-i)
    refine ⟨∑ i, E i, Finset.sum_nonneg fun i _ => by unfold E; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB i)) (hC _), fun x => ?_⟩
    have hprod : (fun y => G y * F y) = fun _ => (1 : ℝ) :=
      funext fun y => inv_mul_cancel₀ (hpos y).ne'
    have he := iteratedDeriv_fun_mul (n := n) (hg n |>.contDiffAt (x := x))
      (hs n |>.contDiffAt (x := x))
    rw [hprod, iteratedDeriv_const, ite_eq_right hn, Finset.sum_range_succ] at he
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero] at he
    have hsum : iteratedDeriv n G x * F x =
        -(∑ i : Fin n, (n.choose i : ℝ) * iteratedDeriv i G x * iteratedDeriv (n-i) F x) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (n.choose i : ℝ) * iteratedDeriv i G x * iteratedDeriv (n-i) F x)]
      linarith only [he]
    have hcap : |iteratedDeriv n G x| * F x ≤ ∑ i : Fin n, E i := by
      rw [← abs_of_pos (hpos x), ← abs_mul, hsum, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      calc
        _ ≤ (n.choose i : ℝ) * (B i * G x) * (C (n-i) * F x) := by
          apply mul_le_mul _ (hCx (n-i) x) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB i) (inv_nonneg.mpr (hpos x).le)))
          exact mul_le_mul_of_nonneg_left (hBx i x) (Nat.cast_nonneg _)
        _ = E i := by
          have hGF : G x * F x = 1 := congrFun hprod x
          unfold E
          calc
            _ = (n.choose i : ℝ) * B i * C (n-i) * (G x * F x) := by ring
            _ = _ := by rw [hGF, mul_one]
    apply (le_div_iff₀ (hpos x)).mpr at hcap
    simpa only [div_eq_mul_inv, G] using hcap

private theorem iteratedDeriv_exp_multiple (a : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y => Real.exp (a*y)) x = a^k * Real.exp (a*x) :=
  congrFun (iteratedDeriv_exp_const_mul k a) x

private theorem exists_bound_iteratedDeriv_chargeLogDenominator
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (j k : ℕ) :
    let p (t : ℝ) := deflection (orderedExponential c A t) t
    let D (x : ℝ) := Real.exp ((j - 1 : ℝ)*x) +
      A.fixedPoint⁻¹ * Real.exp ((j : ℝ)*x) + A.strength * chargeLogMoment p j 0 x
    ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv k D x| ≤ C * D x := by
  dsimp only
  let p (t : ℝ) := deflection (orderedExponential c A t) t
  have hp : Measurable p := measurable_ordered_deflection c A
  have hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0) :=
    fun z hz => (hCharge z hz).1
  have hnn (t : ℝ) (_ : t > 0) : 0 ≤ p t := deflection_nonneg (orderedExponential c A t) t
  obtain ⟨C,hC,hCx⟩ := exists_bound_iteratedDeriv_chargeLogMoment p hp hnn hInt j k 0
  let a : ℝ := (j : ℝ) - 1
  let b : ℝ := j
  let f (x : ℝ) := Real.exp (a*x)
  let g (x : ℝ) := A.fixedPoint⁻¹ * Real.exp (b*x)
  let q (x : ℝ) := A.strength * chargeLogMoment p j 0 x
  have qnn (x : ℝ) : 0 ≤ q x := mul_nonneg A.positive.2.1.le
    (chargeLogMoment_nonneg p hnn j 0 x)
  have hsF : ContDiff ℝ k f := (Real.contDiff_exp.of_le le_top).comp
    (contDiff_const.mul contDiff_id)
  have hsG : ContDiff ℝ k g := contDiff_const.mul ((Real.contDiff_exp.of_le le_top).comp
    (contDiff_const.mul contDiff_id))
  have hsQ : ContDiff ℝ k q := contDiff_const.mul (contDiff_chargeLogMoment p hp hInt j 0 k)
  let M : ℝ := max (|a|^k) (max (|b|^k) C)
  refine ⟨M, (pow_nonneg (abs_nonneg a) _).trans (le_max_left _ _), fun x => ?_⟩
  change |iteratedDeriv k (f + g + q) x| ≤ M * (f x + g x + q x)
  have hfg : ContDiff ℝ k (f + g) := hsF.add hsG
  rw [iteratedDeriv_add hfg.contDiffAt hsQ.contDiffAt,
    iteratedDeriv_add hsF.contDiffAt hsG.contDiffAt]
  have hF : |iteratedDeriv k f x| ≤ M * f x := by
    unfold f
    rw [iteratedDeriv_exp_multiple, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hG : |iteratedDeriv k g x| ≤ M * g x := by
    unfold g
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_multiple, abs_mul, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _), abs_of_pos (inv_pos.mpr A.positive.1)]
    calc
      _ = |b|^k * (A.fixedPoint⁻¹ * Real.exp (b*x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (mul_nonneg (inv_nonneg.mpr A.positive.1.le) (Real.exp_pos _).le)
  have hQ : |iteratedDeriv k q x| ≤ M * q x := by
    unfold q
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos A.positive.2.1]
    calc
      _ ≤ A.strength * (C * chargeLogMoment p j 0 x) :=
        mul_le_mul_of_nonneg_left (hCx x) A.positive.2.1.le
      _ = C * q x := by unfold q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (qnn x)
  calc
    _ ≤ |iteratedDeriv k f x| + |iteratedDeriv k g x| + |iteratedDeriv k q x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ M * f x + M * g x + M * q x := add_le_add (add_le_add hF hG) hQ
    _ = _ := by ring

/-- The solved charge divided by a nonnegative integer power of its argument
has logarithmic derivatives uniformly bounded relative to its value. Orders
zero and one of the dividing power give the charge and the divided charge. -/
theorem exists_bound_iteratedDeriv_solvedCharge_exp
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (j k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x,
      |iteratedDeriv k (fun y => A.u (Real.exp y) / (Real.exp y)^j) x| ≤
        C * (A.u (Real.exp x) / (Real.exp x)^j) := by
  let p (t : ℝ) := deflection (orderedExponential c A t) t
  let D (x : ℝ) := Real.exp ((j - 1 : ℝ)*x) +
    A.fixedPoint⁻¹ * Real.exp ((j : ℝ)*x) + A.strength * chargeLogMoment p j 0 x
  have hp : Measurable p := measurable_ordered_deflection c A
  have hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0) :=
    fun z hz => (hCharge z hz).1
  have hnn (t : ℝ) (_ : t > 0) : 0 ≤ p t := deflection_nonneg (orderedExponential c A t) t
  have hpos (x : ℝ) : 0 < D x := by
    unfold D
    positivity [Real.exp_pos ((j - 1 : ℝ)*x), A.positive.1, A.positive.2.1,
      chargeLogMoment_nonneg p hnn j 0 x]
  have hExp (a : ℝ) (n : ℕ) : ContDiff ℝ n (fun y => Real.exp (a*y)) :=
    (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hs (n : ℕ) : ContDiff ℝ n D :=
    ((hExp _ n).add (contDiff_const.mul (hExp _ n))).add
      (contDiff_const.mul (contDiff_chargeLogMoment p hp hInt j 0 n))
  have heq (x : ℝ) : D x = (Real.exp x)^j * (A.u (Real.exp x))⁻¹ := by
    rw [(hCharge (Real.exp x) (Real.exp_pos _)).2]
    unfold D chargeLogMoment
    simp only [Nat.add_zero, chargeResolventMoment, zero_add, pow_one]
    rw [sub_mul, one_mul, Real.exp_sub, Real.exp_nat_mul]
    ring
  have hi : (fun x => (D x)⁻¹) = fun x => A.u (Real.exp x) / (Real.exp x)^j := by
    funext x
    rw [heq, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  obtain ⟨C,hC,hCx⟩ := exists_bound_iteratedDeriv_inv_of_relative D hpos hs
    (exists_bound_iteratedDeriv_chargeLogDenominator A c hCharge j) k
  rw [hi] at hCx
  exact ⟨C,hC,fun x => by simpa only [congrFun hi x] using hCx x⟩

end QG.Scalar.Scattering
