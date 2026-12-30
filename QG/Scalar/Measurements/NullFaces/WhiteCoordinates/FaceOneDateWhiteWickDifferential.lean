import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section

open Filter Set
open scoped ContDiff Topology
open QG.ScalarModel QG.Boson
open QG.Scalar.Evaporation.TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

section Differential

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Translation and a linear chart preserve the full differential bound. -/
theorem wick_fderiv_affine_le (L : G →L[ℝ] E) (y : E) (x : G) (n : ℕ)
    {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f (y + L x)) :
    ‖iteratedFDeriv ℝ n (fun z => f (y + L z)) x‖ ≤
      ‖iteratedFDeriv ℝ n f (y + L x)‖ * ‖L‖ ^ n := by
  let g := fun z => f (y + z)
  have hg : ContDiffAt ℝ ∞ g (L x) :=
    hf.comp (L x) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U₀, hU₀, hUg₀⟩ := hg.contDiffOn (by simp : (n : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨U, hSub, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  have hUg := hUg₀.mono hSub
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hmem : x ∈ L ⁻¹' U := hxU
  have he := L.iteratedFDerivWithin_comp_right hUg hU.uniqueDiffOn
    hpre.uniqueDiffOn hxU (i := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hpre hmem, iteratedFDerivWithin_of_isOpen _ hU hxU]
    at he
  change ‖iteratedFDeriv ℝ n (g ∘ L) x‖ ≤ _
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show g = (fun z => f (y + z)) from rfl, iteratedFDeriv_comp_add_left]

/-- A common per-derivative scale is stable under a product of symbols. -/
theorem wick_fderiv_mul_le_up_to (x : E) (n : ℕ) {f g : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℕ → ℝ} (hA₀ : ∀ j, 0 ≤ A j)
    (hA : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A j * s^j)
    (hB : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B j * s^j) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤ leibnizConstant A B n * s^n := by
  obtain ⟨U₀,hU₀,hfU₀⟩ := hf.contDiffOn (by simp : (n : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨V₀,hV₀,hgV₀⟩ := hg.contDiffOn (by simp : (n : ℕ∞ω) ≤ ∞) (by simp)
  obtain ⟨U, hSubU, hU, hx⟩ := mem_nhds_iff.mp hU₀
  obtain ⟨V, hSubV, hV, hx'⟩ := mem_nhds_iff.mp hV₀
  have hfU := hfU₀.mono hSubU
  have hgV := hgV₀.mono hSubV
  have hUV := hU.inter hV
  have hxUV : x ∈ U ∩ V := ⟨hx,hx'⟩
  have he := norm_iteratedFDerivWithin_mul_le (hfU.mono inter_subset_left)
    (hgV.mono inter_subset_right) hUV.uniqueDiffOn hxUV le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hUV hxUV] at he
  refine he.trans ?_
  rw [leibnizConstant, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ (n.choose j : ℝ) * (A j * s^j) * (B (n-j) * s^(n-j)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA j hjn) (Nat.cast_nonneg _)) (hB (n-j) (Nat.sub_le _ _))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA₀ j) (pow_nonneg hs j)))
    _ = _ := by
      rw [show s^n = s^j * s^(n-j) by rw [← pow_add, Nat.add_sub_of_le hjn]]
      ring

/-- A common per-derivative scale is stable under a product of symbols. -/
theorem wick_fderiv_mul_le (x : E) (n : ℕ) {f g : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℕ → ℝ} (hA₀ : ∀ j, 0 ≤ A j)
    (hA : ∀ j, ‖iteratedFDeriv ℝ j f x‖ ≤ A j * s^j)
    (hB : ∀ j, ‖iteratedFDeriv ℝ j g x‖ ≤ B j * s^j) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤ leibnizConstant A B n * s^n :=
  wick_fderiv_mul_le_up_to x n hf hg hs hA₀ (fun j _ => hA j) (fun j _ => hB j)

/-- A smooth profile constant outside the radius-two ball has uniformly
bounded full derivatives, including its transition boundary. -/
theorem wick_fderiv_constant_tail [ProperSpace E] {f : E → ℂ} (hf : ContDiff ℝ ∞ f)
    (b : ℂ) (hTail : ∀ x : E, 2 < ‖x‖ → f x = b) (n : ℕ) :
    ∃ D ≥ 0, ∀ x : E, ‖iteratedFDeriv ℝ n f x‖ ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousOn
  refine ⟨max ‖b‖ D, (norm_nonneg b).trans (le_max_left _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 2
  · exact (hD x (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)).trans
      (le_max_right _ _)
  · have hNear : f =ᶠ[𝓝 x] (fun _ => b) :=
      (continuous_norm.continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hx))).mono hTail
    rw [(hNear.iteratedFDeriv ℝ n).eq_of_nhds]
    by_cases hn : n = 0
    · subst n
      simpa only [norm_iteratedFDeriv_zero] using le_max_left ‖b‖ D
    · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
      positivity

end Differential
end QG.Scalar.Laboratory
