import QG.Scalar.Fields.SplitStress.LabSplitTranslate

/-! Joint continuity in the Schwartz profile and its centre. -/

noncomputable section

open Filter Metric Set SchwartzMap
open scoped ContDiff Topology BoundedContinuousFunction

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel (Space3 Test)

set_option autoImplicit false
set_option maxHeartbeats 600000

private def translationBound (k n : ℕ) (M : ℝ) (f : Test) : ℝ :=
  2 ^ k * (SchwartzMap.seminorm ℝ k n f + M ^ k * SchwartzMap.seminorm ℝ 0 n f)

private theorem translationBound_nonneg (k n : ℕ) {M : ℝ} (hM : 0 ≤ M) (f : Test) :
    0 ≤ translationBound k n M f := by
  unfold translationBound
  positivity

private theorem weighted_derivative_le (k n : ℕ) (f : Test) {x y : Space3} {M : ℝ}
    (hM : 0 ≤ M) (hxy : ‖x - y‖ ≤ M) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f : Space3 → ℝ) y‖ ≤ translationBound k n M f := by
  have hnorm : ‖x‖ ≤ ‖y‖ + M := by
    calc
      ‖x‖ = ‖y + (x - y)‖ := by congr 1; abel
      _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + M := add_le_add_right hxy _
  have hpow : ‖x‖ ^ k ≤ 2 ^ k * (‖y‖ ^ k + M ^ k) := calc
    _ ≤ (‖y‖ + M) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ ≤ 2 ^ (k - 1) * (‖y‖ ^ k + M ^ k) := add_pow_le (norm_nonneg _) hM _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le _ _)) (by positivity)
  have h0 : ‖iteratedFDeriv ℝ n (f : Space3 → ℝ) y‖ ≤ SchwartzMap.seminorm ℝ 0 n f := by
    simpa only [pow_zero, one_mul] using f.le_seminorm ℝ 0 n y
  calc
    _ ≤ (2 ^ k * (‖y‖ ^ k + M ^ k)) * ‖iteratedFDeriv ℝ n (f : Space3 → ℝ) y‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ k * (‖y‖ ^ k * ‖iteratedFDeriv ℝ n (f : Space3 → ℝ) y‖ +
        M ^ k * ‖iteratedFDeriv ℝ n (f : Space3 → ℝ) y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (f.le_seminorm ℝ k n y) (mul_le_mul_of_nonneg_left h0 (by positivity)))
      (by positivity)

private theorem translation_seminorm_le (k n : ℕ) (f : Test) {a : Space3} {M : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) :
    SchwartzMap.seminorm ℝ k n (compSubConstCLM ℝ a f) ≤ translationBound k n M f := by
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (translationBound_nonneg k n hM f)
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => f (y - a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  exact weighted_derivative_le k n f hM (by rwa [sub_sub_cancel])

set_option maxSynthPendingDepth 12 in
private theorem translation_sub_seminorm_le (k n : ℕ) (f : Test) {a b : Space3} {M : ℝ}
    (hM : 0 ≤ M) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    SchwartzMap.seminorm ℝ k n (compSubConstCLM ℝ b f - compSubConstCLM ℝ a f) ≤
      translationBound k (n + 1) M f * ‖b - a‖ := by
  apply SchwartzMap.seminorm_le_bound ℝ k n _
    (mul_nonneg (translationBound_nonneg k (n + 1) hM f) (norm_nonneg _))
  intro x
  have smooth (c : Space3) : ContDiff ℝ n (fun y : Space3 => f (y - c)) :=
    (f.smooth n).comp (contDiff_id.sub contDiff_const)
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n
    ((fun y : Space3 => f (y - b)) - (fun y => f (y - a))) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply (smooth b).contDiffAt (smooth a).contDiffAt,
    iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
  have hDiff := (f.smooth ⊤).differentiable_iteratedFDeriv (m := n)
    (by exact_mod_cast ENat.natCast_lt_top n)
  have hgrad (y : Space3) (hy : y ∈ closedBall x M) :
      ‖fderiv ℝ (‖x‖ ^ k • iteratedFDeriv ℝ n (f : Space3 → ℝ)) y‖ ≤
        translationBound k (n + 1) M f := by
    rw [fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_fderiv_iteratedFDeriv]
    exact weighted_derivative_le k (n + 1) f hM
      (by simpa only [mem_closedBall, dist_comm y x, dist_eq_norm] using hy)
  have hIn (c : Space3) (hc : ‖c‖ ≤ M) : x - c ∈ closedBall x M := by
    simpa only [mem_closedBall, dist_comm (x - c) x, dist_eq_norm, sub_sub_cancel] using hc
  have hmean := (convex_closedBall x M).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hDiff y).const_smul (‖x‖ ^ k)) hgrad (hIn a ha) (hIn b hb)
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity),
    show (x - b) - (x - a) = -(b - a) by abel, norm_neg] at hmean
  exact hmean

/-- Translating a Schwartz test is jointly continuous in the translation and
the test, in the full Schwartz topology. -/
theorem profile_translation_continuous :
    Continuous (fun p : Space3 × Test => SchwartzMap.compSubConstCLM ℝ p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  apply ((schwartz_withSeminorms ℝ Space3 ℝ).tendsto_nhds _ _).2
  rintro ⟨k, n⟩ ε hε
  let M := ‖p.1‖ + 1
  have hp : ‖p.1‖ ≤ M := le_add_of_nonneg_right zero_le_one
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  let B (q : Space3 × Test) :=
    translationBound k n M (q.2 - p.2) + translationBound k (n + 1) M p.2 * ‖q.1 - p.1‖
  have hSem (i j : ℕ) : Continuous (SchwartzMap.seminorm ℝ i j : Test → ℝ) :=
    (schwartz_withSeminorms ℝ Space3 ℝ).continuous_seminorm (i, j)
  have hB : Continuous B := by
    have hsub : Continuous (fun q : Space3 × Test => q.2 - p.2) :=
      continuous_snd.sub continuous_const
    exact (continuous_const.mul (((hSem k n).comp hsub).add
      (continuous_const.mul ((hSem 0 n).comp hsub)))).add
        (continuous_const.mul (continuous_fst.sub continuous_const).norm)
  have hlim : Tendsto B (𝓝 p) (𝓝 0) := by
    simpa only [B, translationBound, sub_self, map_zero, norm_zero, mul_zero, add_zero] using hB.tendsto p
  have hnear : ∀ᶠ q : Space3 × Test in 𝓝 p, q.1 ∈ ball p.1 1 :=
    continuous_fst.continuousAt (ball_mem_nhds _ zero_lt_one)
  filter_upwards [hnear, hlim.eventually (Iio_mem_nhds hε)] with q hq hsmall
  have hqM : ‖q.1‖ ≤ M := by
    have hqdist : ‖q.1 - p.1‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hq
    calc
      ‖q.1‖ = ‖(q.1 - p.1) + p.1‖ := by rw [sub_add_cancel]
      _ ≤ ‖q.1 - p.1‖ + ‖p.1‖ := norm_add_le _ _
      _ ≤ M := by dsimp only [M]; linarith
  apply lt_of_le_of_lt _ hsmall
  change SchwartzMap.seminorm ℝ k n (compSubConstCLM ℝ q.1 q.2 - compSubConstCLM ℝ p.1 p.2) ≤ B q
  rw [show compSubConstCLM ℝ q.1 q.2 - compSubConstCLM ℝ p.1 p.2 =
      compSubConstCLM ℝ q.1 (q.2 - p.2) +
        (compSubConstCLM ℝ q.1 p.2 - compSubConstCLM ℝ p.1 p.2) by rw [map_sub]; abel]
  exact le_trans (map_add_le_add _ _ _) (add_le_add
    (translation_seminorm_le k n _ hM hqM) (translation_sub_seminorm_le k n _ hM hp hqM))

/-- Evaluation at a varying centre is continuous for varying Schwartz tests. -/
theorem profile_eval_continuous : Continuous (fun p : Space3 × Test => p.2 p.1) := by
  have h : Continuous (fun p : (Space3 →ᵇ ℝ) × Space3 => p.1 p.2) :=
    continuous_eval
  exact h.comp (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ).continuous.comp
    continuous_snd).prodMk continuous_fst)

end QG.Scalar.Measurements.Laboratory
