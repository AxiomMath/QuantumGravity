import QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Bounds for the bounded compressions used in the stationary expansion. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace

namespace QG.Scalar.Scattering
open ScalarModel BoundedInteraction

open private exponential_hasDerivAt from QG.Scalar.Scattering.Collision.Generators.BoundedExponentialInteraction

variable {H : Hilbert}

/-- The bounded compression Taylor remainder is controlled by the next vector power. -/
theorem boundedCollision_taylor_remainder_le (A : Op H) (hA : IsSelfAdjoint A)
    (v : H.E) (n : ℕ) :
    ‖exp (Complex.I • A) v -
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (Complex.I ^ k • (A^k) v)‖ ≤
      ‖(A^(n+1)) v‖ / ((n + 1).factorial : ℝ) := by
  let G := Group.exponentialGroup A hA
  let F (t : ℝ) := G.U t v
  let w (k : ℕ) := (A^k) v
  have hder (k : ℕ) (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.I ^ k • G.U s (w k))
        (Complex.I ^ (k + 1) • G.U t (w (k + 1))) t := by
    have he : A (G.U t (w k)) = G.U t (w (k+1)) := by
      have hc : Commute A (t • (Complex.I • A)) :=
        ((Commute.refl A).smul_right Complex.I).smul_right t
      change A (exp (t • (Complex.I • A)) (w k)) =
        exp (t • (Complex.I • A)) ((A^(k+1)) v)
      rw [pow_succ', ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        hc.exp_right.eq, mul_apply_eq_comp, mul_apply_eq_comp]
      rfl
    have h := (exponential_hasDerivAt A (w k) t).const_smul (Complex.I ^ k)
    change HasDerivAt (fun s => Complex.I ^ k • G.U s (w k))
      (Complex.I ^ k • Complex.I • A (G.U t (w k))) t at h
    simpa only [he, pow_succ, mul_smul] using h
  have hd (k : ℕ) (hk : k ≤ n + 1) :
      iteratedDeriv k F = fun t : ℝ => Complex.I ^ k • G.U t (w k) := by
    induction k with
    | zero => simp [F,w]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun t => (hder k t).deriv
  have hF : ContDiff ℝ (n + 1 : ℕ) F := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro k hk
      rw [hd k hk]
      exact continuous_const.smul (G.continuous (w k))
    · intro k hk
      rw [hd k hk.le]
      exact fun t => (hder k t).differentiableAt
  have hI : (0 : ℝ) ≤ 1 := zero_le_one
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdw (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k F (Icc (0 : ℝ) 1) t =
        Complex.I ^ k • G.U t (w k) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hF.of_le (by exact_mod_cast hk)).contDiffAt) ht,
      hd k hk]
  have hpoly : taylorWithinEval F n (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (Complex.I ^ k • w k) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdw k (by have := Finset.mem_range.mp hk; omega) 0 ⟨le_rfl, hI⟩, G.zero]
    simp
  have hTaylor := taylor_integral_remainder (n := n) (x := (1 : ℝ)) (x₀ := 0)
    (show ContDiffOn ℝ (n + 1 : ℕ) F (uIcc (0 : ℝ) 1) from
      uIcc_of_le hI ▸ hF.contDiffOn)
  rw [uIcc_of_le hI, hpoly] at hTaylor
  have hF₁ : F 1 = exp (Complex.I • A) v := by
    change exp ((1 : ℝ) • (Complex.I • A)) v = _
    rw [one_smul]
  rw [← hF₁]
  change ‖F 1 - _‖ ≤ ‖w (n+1)‖ / _
  rw [hTaylor]
  let g (t : ℝ) := ((1 - t) ^ n / (n.factorial : ℝ)) * ‖w (n + 1)‖
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖((1 - t) ^ n / (n.factorial : ℝ)) • iteratedDerivWithin (n + 1) F (Icc 0 1) t‖ ≤ g t := by
    intro t ht
    rw [hdw (n + 1) le_rfl t ⟨ht.1.le, ht.2⟩, norm_smul, norm_smul, norm_pow,
      Complex.norm_I, one_pow, one_mul, LinearIsometryEquiv.norm_map]
    rw [Real.norm_of_nonneg (by positivity [sub_nonneg.mpr ht.2])]
  have hg : IntervalIntegrable g volume 0 1 := (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hI (Eventually.of_forall hbound) hg).trans_eq ?_
  have hint : (∫ t in (0 : ℝ)..1, (1 - t)^n) = (1 : ℝ) / (n + 1) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y ^ n), sub_self, sub_zero, integral_pow]
    simp
  unfold g
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, hint,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [div_div, mul_comm (1 / _), mul_one_div]

/-- Over time one, a bounded self-adjoint perturbation costs its norm. -/
theorem boundedCollision_exp_add_sub_le (A B : Op H) (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (v : H.E) :
    ‖exp (Complex.I • (A+B)) v - exp (Complex.I • A) v‖ ≤ ‖B‖ * ‖v‖ := by
  let G := Group.exponentialGroup A hA
  have he : G.orbit B 1 v = exp (Complex.I • (A+B)) v := by
    rw [Group.orbit_exponentialGroup A B hA hB, one_smul]
  rw [← he, G.orbit_duhamel]
  have he₀ : exp (Complex.I • A) v = G.U 1 v := by
    change _ = exp ((1 : ℝ) • (Complex.I • A)) v
    rw [one_smul]
  rw [he₀, add_sub_cancel_left]
  have hb (s : ℝ) : ‖G.U (1-s) (Complex.I • B (G.orbit B s v))‖ ≤ ‖B‖ * ‖v‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul, ← G.orbit_norm hB s v]
    exact B.le_opNorm _
  exact (intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (Eventually.of_forall fun s _ => hb s) (intervalIntegrable_const)).trans_eq (by simp)


end QG.Scalar.Scattering
