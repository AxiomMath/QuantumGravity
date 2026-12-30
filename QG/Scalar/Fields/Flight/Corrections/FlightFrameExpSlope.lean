import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_exp_slope {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (hOne : ‖(1:E)‖ ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    {A : ℝ → E} {t : ℝ} (hA : DifferentiableAt ℝ A t) (ha : ‖A t‖ ≤ M) :
    ‖deriv (fun s => NormedSpace.exp (-A s)) t‖ ≤ Real.exp (M+1) * ‖deriv A t‖ := by
  let R := M + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hExp (x y : E) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
      ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ Real.exp R * ‖x - y‖ := by
    have hxPow (n : ℕ) : ‖x ^ n‖ ≤ R ^ n := by
      cases n with
      | zero => simpa only [pow_zero] using hOne
      | succ n =>
          exact (norm_pow_le' _ (Nat.succ_pos n)).trans
            (pow_le_pow_left₀ (norm_nonneg _) hx _)
    have hPow (n : ℕ) : ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤
        ((n : ℝ) + 1) * R ^ n * ‖x - y‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
          have he : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
              x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by
            rw [pow_succ x (n + 1), pow_succ y (n + 1), mul_sub, sub_mul,
              sub_add_sub_cancel]
          rw [he]
          calc
            _ ≤ ‖x ^ (n + 1) * (x - y)‖ + ‖(x ^ (n + 1) - y ^ (n + 1)) * y‖ :=
              norm_add_le _ _
            _ ≤ R ^ (n + 1) * ‖x - y‖ + (((n : ℝ) + 1) * R ^ n * ‖x - y‖) * R :=
              add_le_add ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (hxPow (n + 1)) (norm_nonneg _)))
                ((norm_mul_le _ _).trans
                  (mul_le_mul ih hy (norm_nonneg _) (by positivity)))
            _ = _ := by rw [Nat.cast_succ, pow_succ R n]; ring
    let g (n : ℕ) : E := ((Nat.factorial n : ℝ)⁻¹) • (x ^ n - y ^ n)
    have hg : HasSum g (NormedSpace.exp x - NormedSpace.exp y) := by
      simpa only [g, smul_sub] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x).sub
          (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) y)
    have hg0 : g 0 = 0 := by simp [g]
    have hTail : (∑' n : ℕ, g (n + 1)) = NormedSpace.exp x - NormedSpace.exp y := by
      simpa only [Finset.sum_range_one, hg0, zero_add] using
        (hg.summable.sum_add_tsum_nat_add 1).trans hg.tsum_eq
    let b (n : ℕ) : ℝ := ‖x - y‖ * (R ^ n / (Nat.factorial n : ℝ))
    have hb : HasSum b (‖x - y‖ * Real.exp R) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp R).mul_left _
    have hDom (n : ℕ) : ‖g (n + 1)‖ ≤ b n := by
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      refine (mul_le_mul_of_nonneg_left (hPow n) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      dsimp only [b]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hn, hf]
    have hAbs : Summable (fun n : ℕ => ‖g (n + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hDom hb.summable
    calc
      _ = ‖∑' n : ℕ, g (n + 1)‖ := by rw [hTail]
      _ ≤ ∑' n : ℕ, ‖g (n + 1)‖ := norm_tsum_le_tsum_norm hAbs
      _ ≤ ∑' n : ℕ, b n := hAbs.tsum_le_tsum hDom hb.summable
      _ = _ := hb.tsum_eq.trans (mul_comm _ _)
  let F : ℝ → E := fun s => NormedSpace.exp (-A s)
  have hD : DifferentiableAt ℝ F t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (-A t)).differentiableAt.comp t hA.neg
  have hAt : ‖A t‖ < R := ha.trans_lt (by dsimp [R]; linarith)
  have hNear : ∀ᶠ s in 𝓝 t, ‖A s‖ < R :=
    hA.continuousAt.norm.eventually_lt_const hAt
  change ‖deriv F t‖ ≤ Real.exp R * ‖deriv A t‖
  refine le_of_tendsto_of_tendsto hD.hasDerivAt.tendsto_slope.norm
    (tendsto_const_nhds.mul hA.hasDerivAt.tendsto_slope.norm) ?_
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with s hs
  have hDiff : ‖F s - F t‖ ≤ Real.exp R * ‖A s - A t‖ := by
    simpa only [F, neg_sub_neg, norm_sub_rev, norm_neg] using
      hExp (-A s) (-A t) (by simpa only [norm_neg] using hs.le)
        (by simpa only [norm_neg] using hAt.le)
  simp only [slope_def_module, norm_smul]
  exact (mul_le_mul_of_nonneg_left hDiff (norm_nonneg _)).trans_eq (mul_left_comm _ _ _)

end QG.Scalar.Fields
