import QG.Scalar.Scattering.Collision.Generators.CollisionRemainder
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The finite Taylor expansion of the signed collision evolution along its actual graph orbit. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

private theorem collisionOrbit_continuous {c : Constants} (x : Realized c) (v : x.H.E) :
    Continuous (fun t : ℝ => collisionUnitary x t v) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact boundedTendsto x.K waveBB (waveBB t) v (C := 1)
    (Eventually.of_forall fun s => ae_of_all _ fun e => (waveNorm s e).le)
    (ae_of_all _ fun e =>
      (show Continuous (fun s : ℝ => wave s e) by unfold wave; fun_prop).tendsto t)

/-- Taylor expansion at collision time one with the factorial remainder,
on any finite orbit of the actual closed generator. -/
theorem collision_taylor_remainder_le {c : Constants} {x : Realized c}
    (v : ℕ → x.H.E) (n : ℕ)
    (hv : ∀ k ≤ n, Graph x.K.operator (v k) (v (k + 1))) :
    ‖collision x 1 (v 0) -
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (Complex.I ^ k • v k)‖ ≤
      ‖v (n + 1)‖ / ((n + 1).factorial : ℝ) := by
  let F (t : ℝ) := collisionUnitary x t (v 0)
  have hder (k : ℕ) (hk : k ≤ n) (t : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.I ^ k • collisionUnitary x s (v k))
        (Complex.I ^ (k + 1) • collisionUnitary x t (v (k + 1))) t := by
    simpa only [Pi.smul_def, pow_succ, mul_smul] using
      (collisionUnitary_deriv (hv k hk) t).const_smul (Complex.I ^ k)
  have hd (k : ℕ) (hk : k ≤ n + 1) :
      iteratedDeriv k F = fun t : ℝ => Complex.I ^ k • collisionUnitary x t (v k) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun t => (hder k (by omega) t).deriv
  have hF : ContDiff ℝ (n + 1 : ℕ) F := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro k hk
      rw [hd k hk]
      exact continuous_const.smul (collisionOrbit_continuous x (v k))
    · intro k hk
      rw [hd k hk.le]
      exact fun t => (hder k (by omega) t).differentiableAt
  have hI : (0 : ℝ) ≤ 1 := zero_le_one
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdw (k : ℕ) (hk : k ≤ n + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k F (Icc (0 : ℝ) 1) t =
        Complex.I ^ k • collisionUnitary x t (v k) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU ((hF.of_le (by exact_mod_cast hk)).contDiffAt) ht,
      hd k hk]
  have hzero (y : x.H.E) : collisionUnitary x 0 y = y := by
    change x.K.bounded (wave 0) y = y
    rw [waveZero, boundedOne]
  have hpoly : taylorWithinEval F n (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (Complex.I ^ k • v k) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdw k (by have := Finset.mem_range.mp hk; omega) 0 ⟨le_rfl, hI⟩, hzero]
    simp
  have hTaylor := taylor_integral_remainder (n := n) (x := (1 : ℝ)) (x₀ := 0)
    (show ContDiffOn ℝ (n + 1 : ℕ) F (uIcc (0 : ℝ) 1) from
      uIcc_of_le hI ▸ hF.contDiffOn)
  rw [uIcc_of_le hI, hpoly] at hTaylor
  change ‖F 1 - _‖ ≤ _
  rw [hTaylor]
  let g (t : ℝ) := ((1 - t) ^ n / (n.factorial : ℝ)) * ‖v (n + 1)‖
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

end QG.Scalar.Scattering
