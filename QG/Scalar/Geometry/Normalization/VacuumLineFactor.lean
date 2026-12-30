import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Continuous Taylor factors at a zero of prescribed order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

/-- If the lower Taylor coefficients vanish, factoring out the
corresponding power gives a measurable function continuous at the origin. -/
theorem exists_taylor_factor_at_zero {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hjet : ∀ k < n, iteratedDeriv k f 0 = 0) :
    ∃ A : ℝ → ℝ, Measurable A ∧ Continuous A ∧
      A 0 = iteratedDeriv n f 0 / n.factorial ∧ ∀ t, f t = t^n * A t := by
  let c := iteratedDeriv n f 0 / n.factorial
  let A (t : ℝ) := if t = 0 then c else f t / t^n
  have hf₀ : f 0 = 0 := by simpa only [iteratedDeriv_zero] using hjet 0 hn
  have hA₀ : A 0 = c := by simp [A]
  refine ⟨A, Measurable.ite (measurableSet_singleton 0) measurable_const
    (hf.continuous.measurable.div (measurable_id.pow_const _)), ?_, hA₀, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    swap
    · have hconst : ∀ᶠ y : ℝ in 𝓝 t, y ≠ 0 := isOpen_compl_singleton.mem_nhds ht
      apply (hf.continuous.continuousAt.div (continuousAt_id.pow n) (pow_ne_zero n ht)).congr
      filter_upwards [hconst] with y hy
      simp [A, hy]
    subst t
    have hTaylor (t : ℝ) : taylorWithinEval f n univ 0 t = t^n * c := by
      rw [taylor_within_apply, Finset.sum_range_succ]
      have hz : (∑ k ∈ Finset.range n,
          ((k.factorial : ℝ)⁻¹ * (t - 0)^k) • iteratedDerivWithin k f univ 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [iteratedDerivWithin_univ, hjet k (Finset.mem_range.mp hk), smul_zero]
      rw [hz, zero_add, iteratedDerivWithin_univ, sub_zero, smul_eq_mul]
      unfold c
      ring
    have hlim := Real.taylor_tendsto convex_univ (mem_univ (0 : ℝ)) hf.contDiffOn
    simp only [nhdsWithin_univ, hTaylor, sub_zero] at hlim
    rw [ContinuousAt, hA₀]
    have hlim' := hlim.add_const c
    rw [zero_add] at hlim'
    refine hlim'.congr fun t => ?_
    by_cases ht : t = 0
    · simp [ht, hf₀, A, zero_pow hn.ne']
    · rw [show A t = f t / t^n from ite_eq_right ht, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
      ring
  · intro t
    by_cases ht : t = 0
    · simp [ht, hf₀, zero_pow hn.ne']
    · rw [show A t = f t / t^n from ite_eq_right ht, mul_div_cancel₀ _ (pow_ne_zero _ ht)]

end QG.Scalar.Geometry
