import QG.Scalar.Scattering.Collision.Generators.CollisionTaylor
import QG.Spectral.SparseDisplacement

/-! Taylor expansion along a finite graph chain of an arbitrary Stone generator. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering

open ScalarModel Recognition Spectral

/-- The degree-`n` Taylor remainder at any real time is controlled
by the norm of the next graph vector. -/
theorem datedColour_taylor {H : Hilbert} {G : Spectrum H} {U : ℝ → Unitary H H}
    (h : Stone G U) (t : ℝ) (v : ℕ → H.E) (n : ℕ)
    (hv : ∀ k ≤ n, Graph G.operator (v k) (v (k+1))) :
    ‖U t (v 0) -
      ∑ k ∈ Finset.range (n+1), (((t : ℂ)*Complex.I)^k / (k.factorial : ℂ)) • v k‖ ≤
      |t|^(n+1) * ‖v (n+1)‖ / ((n+1).factorial : ℝ) := by
  let a : ℂ := (t : ℂ) * Complex.I
  let F (s : ℝ) := U (t*s) (v 0)
  have hOrbit (w : H.E) : Continuous fun s => U s w := by
    simp_rw [h.1]
    change Continuous fun s => G.bounded (Recognition.wave s) w
    apply continuous_iff_continuousAt.mpr
    intro s
    exact boundedTendsto G waveBB (waveBB s) w (C := 1)
      (Eventually.of_forall fun r => ae_of_all _ fun q => (waveNorm r q).le)
      (ae_of_all _ fun q =>
        (show Continuous (fun r : ℝ => wave r q) by unfold wave; fun_prop).tendsto s)
  have hder (k : ℕ) (hk : k ≤ n) (s : ℝ) :
      HasDerivAt (fun r : ℝ => a ^ k • U (t*r) (v k))
        (a ^ (k+1) • U (t*s) (v (k+1))) s := by
    have hDate : HasDerivAt (fun r : ℝ => t*r) t s := by
      simpa using (hasDerivAt_id s).const_mul t
    have hBase := ((stoneAlong h (hv k hk) (t*s)).2).scomp s hDate
    change HasDerivAt (fun r => U (t*r) (v k)) (t • (Complex.I • U (t*s) (v (k+1)))) s at hBase
    have hScalar (w : H.E) : t • (Complex.I • w) = a • w := by
      rw [← Complex.coe_smul, smul_smul]
    rw [hScalar] at hBase
    have hd := hBase.const_smul (a^k)
    change HasDerivAt (fun r : ℝ => a ^ k • U (t*r) (v k))
      (a ^ k • (a • U (t*s) (v (k+1)))) s at hd
    rwa [← mul_smul, ← pow_succ] at hd
  have hd (k : ℕ) (hk : k ≤ n+1) :
      iteratedDeriv k F = fun s : ℝ => a ^ k • U (t*s) (v k) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun s => (hder k (by omega) s).deriv
  have hF : ContDiff ℝ (n+1 : ℕ) F := by
    apply contDiff_nat_iff_iteratedDeriv.mpr
    constructor
    · intro k hk
      rw [hd k hk]
      exact continuous_const.smul ((hOrbit (v k)).comp (continuous_const.mul continuous_id))
    · intro k hk
      rw [hd k hk.le]
      exact fun s => (hder k (by omega) s).differentiableAt
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hUnique : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdw (k : ℕ) (hk : k ≤ n+1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin k F (Icc (0 : ℝ) 1) s = a ^ k • U (t*s) (v k) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hUnique ((hF.of_le (by exact_mod_cast hk)).contDiffAt) hs,
      hd k hk]
  have hZero (w : H.E) : U 0 w = w := by
    rw [h.1]
    change G.bounded (Recognition.wave 0) w = w
    rw [waveZero, boundedOne]
  have hPoly : taylorWithinEval F n (Icc (0 : ℝ) 1) 0 1 =
      ∑ k ∈ Finset.range (n+1), (a^k / (k.factorial : ℂ)) • v k := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdw k (Finset.mem_range.mp hk).le 0 ⟨le_rfl, h01⟩, mul_zero, hZero]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, div_eq_mul_inv, mul_comm]
  have hTaylor := taylor_integral_remainder (n := n) (x := (1 : ℝ)) (x₀ := 0)
    (show ContDiffOn ℝ (n+1 : ℕ) F (uIcc (0 : ℝ) 1) from
      uIcc_of_le h01 ▸ hF.contDiffOn)
  rw [uIcc_of_le h01, hPoly] at hTaylor
  have hF₁ : F 1 = U t (v 0) := by simp only [F, mul_one]
  change ‖U t (v 0) - ∑ k ∈ Finset.range (n+1), (a^k / (k.factorial : ℂ)) • v k‖ ≤ _
  rw [← hF₁, hTaylor]
  let g (s : ℝ) := ((1-s)^n / (n.factorial : ℝ)) * (|t|^(n+1) * ‖v (n+1)‖)
  have ha : ‖a‖ = |t| := by simp [a, Real.norm_eq_abs]
  have hBound : ∀ s ∈ Ioc (0 : ℝ) 1,
      ‖((1-s)^n / (n.factorial : ℝ)) • iteratedDerivWithin (n+1) F (Icc 0 1) s‖ ≤ g s := by
    intro s hs
    rw [hdw (n+1) le_rfl s ⟨hs.1.le, hs.2⟩, norm_smul, norm_smul, norm_pow, ha,
      LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by positivity [sub_nonneg.mpr hs.2])]
  have hg : IntervalIntegrable g volume 0 1 :=
    (show Continuous g by unfold g; fun_prop).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le h01 (Eventually.of_forall hBound) hg).trans_eq ?_
  have hint : (∫ s in (0 : ℝ)..1, (1-s)^n) = (1 : ℝ) / (n+1) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun y : ℝ => y ^ n), sub_self, sub_zero, integral_pow]
    simp
  unfold g
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, hint,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  rw [div_div, mul_comm (1 / _), mul_one_div]

end QG.Scalar.Scattering
