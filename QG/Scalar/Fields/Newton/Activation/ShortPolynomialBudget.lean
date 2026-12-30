import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Uniform derivative bounds through a requested order for the selected polynomials. -/

noncomputable section

open Set
open scoped ContDiff Polynomial

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- On a fixed interval, unit error relative to a smooth reference through
order `m` gives a common bound independent of the polynomial and stage. -/
theorem short_polynomial_budget (m : ℕ) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (d : ℝ) :
    ∃ B ≥ (2 : ℝ), ∀ (p : ℝ[X]) (j : ℕ), m ≤ j →
      (∀ k ≤ j, ∀ t ∈ Icc (-d) d, |iteratedDeriv k p.eval t - iteratedDeriv k g t| ≤ 1) →
      ∀ k ≤ m, ∀ t ∈ Icc (-d) d, |iteratedDeriv k p.eval t| ≤ B := by
  have bound (k : Fin (m+1)) : ∃ M : ℝ, ∀ t ∈ Icc (-d) d, |iteratedDeriv k.val g t| ≤ M := by
    have hc := hg.continuous_iteratedDeriv k.val (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.abs.continuousOn
    exact ⟨M, fun t ht => hM ⟨t, ht, rfl⟩⟩
  choose M hM using bound
  let K := Finset.univ.sup' Finset.univ_nonempty M
  refine ⟨max 2 (1 + K), le_max_left _ _, ?_⟩
  intro p j hj hNear k hk t ht
  let i : Fin (m+1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have hi : M i ≤ K := Finset.le_sup' M (Finset.mem_univ i)
  calc
    |iteratedDeriv k p.eval t| =
        |iteratedDeriv k p.eval t - iteratedDeriv k g t + iteratedDeriv k g t| := by
      rw [sub_add_cancel]
    _ ≤ |iteratedDeriv k p.eval t - iteratedDeriv k g t| + |iteratedDeriv k g t| := abs_add_le _ _
    _ ≤ 1 + K := add_le_add (hNear k (hk.trans hj) t ht) ((hM i t ht).trans hi)
    _ ≤ max 2 (1 + K) := le_max_right _ _

end QG.Scalar.Fields
