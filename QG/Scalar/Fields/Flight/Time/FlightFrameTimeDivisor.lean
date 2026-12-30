import QG.Scalar.Geometry.Flow.SignedParameterIntegral

/-! Dividing by a positive phase derivative preserves compact time support and smoothness. -/

noncomputable section

open Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

theorem flight_frame_time_divisor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsCompact K) {b : ℝ}
    {f : E × ℝ → ℂ} (hf : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ f p)
    (hs : ∀ q ∈ K, tsupport (fun s => f (q,s)) ⊆ Ioo 0 b)
    {H : E × ℝ → ℝ} (hH : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H p)
    (hpos : ∀ p ∈ K ×ˢ Icc 0 b, 0 < H p) :
    let a := fun p => f p / (Complex.I * (H p : ℂ))
    let d := fun p : E × ℝ => deriv (fun s => a (p.1,s)) p.2
    (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ a p) ∧
    (∀ q ∈ K, tsupport (fun s => a (q,s)) ⊆ Ioo 0 b) ∧
    (∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ d p) ∧
    (∀ q ∈ K, tsupport (fun s => d (q,s)) ⊆ Ioo 0 b) ∧
    ∃ B ≥ (0:ℝ), ∀ q ∈ K, ∀ s ∈ Icc 0 b,
      ‖a (q,s)‖ ≤ B ∧ a (q,s) * (Complex.I * (H (q,s) : ℂ)) = f (q,s) := by
  intro a d
  have hNe (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 b) : Complex.I * (H p : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hpos p hp).ne')
  have ha (p : E × ℝ) (hp : p ∈ K ×ˢ Icc 0 b) : ContDiffAt ℝ ∞ a p := by
    have hComplex : ContDiffAt ℝ ∞ (fun z => (H z : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (hH p hp)
    have hDenom : ContDiffAt ℝ ∞ (fun z => Complex.I * (H z : ℂ)) p :=
      contDiffAt_const.mul hComplex
    simpa only [a, div_eq_mul_inv] using (hf p hp).mul (hDenom.fun_inv (hNe p hp))
  have haSupport (q : E) (hq : q ∈ K) : tsupport (fun s => a (q,s)) ⊆ Ioo 0 b := by
    simpa only [a, div_eq_mul_inv] using
      (tsupport_mul_subset_left (f := fun s : ℝ => f (q,s))
        (g := fun s => (Complex.I * (H (q,s) : ℂ))⁻¹)).trans (hs q hq)
  refine ⟨ha, haSupport, ?_, ?_, ?_⟩
  · intro p hp
    have haOne : ContDiffAt ℝ 1 a p := (ha p hp).of_le (by simp)
    have hEq : d =ᶠ[𝓝 p] (fun z : E × ℝ => fderiv ℝ a z (0, 1)) := by
      filter_upwards [haOne.eventually (by simp)] with z hz
      have hLine := hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
      exact ((hz.differentiableAt_one.hasFDerivAt.comp z.2 hLine).hasDerivAt).deriv
    have hJoint : ContDiffAt ℝ ∞ (fun z : E × ℝ => fderiv ℝ a z (0, 1)) p :=
      ((ha p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact hJoint.congr_of_eventuallyEq hEq
  · intro q hq
    exact tsupport_deriv_subset.trans (haSupport q hq)
  · have hCont : ContinuousOn a (K ×ˢ Icc 0 b) :=
      fun p hp => (ha p hp).continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := (hK.prod (isCompact_Icc : IsCompact (Icc 0 b))).exists_bound_of_continuousOn hCont
    refine ⟨max B 0, le_max_right _ _, fun q hq s hs => ?_⟩
    exact ⟨(hB (q,s) ⟨hq, hs⟩).trans (le_max_left _ _), div_mul_cancel₀ _ (hNe _ ⟨hq, hs⟩)⟩

end QG.Scalar.Fields
