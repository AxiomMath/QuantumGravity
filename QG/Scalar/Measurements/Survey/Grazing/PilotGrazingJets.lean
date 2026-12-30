import QG.ScalarModel.NullFace
import QG.Scalar.Geometry.Normalization.Vacuum
import Mathlib.Topology.Separation.Regular

/-! Uniform parameter jets on a compact neighborhood of the signed pilot strip. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.BH.RegularFlow QG.Scalar.Geometry
open scoped Classical Topology ContDiff

set_option autoImplicit false

theorem pilotGrazingJets {Y : Param × ℝ → Amp} {O : Set Param}
    {center : Param} {ρ τ δ r : ℝ} (hτ : 0 < τ) (hO : IsOpen O)
    (hSub : closedBall center ρ ⊆ O) (hδ : δ < r)
    (hs : ∀ p ∈ O ×ˢ Icc (-τ) τ, SmoothEnergy (Y p) ∧ xNorm 6 (Y p) ≤ δ)
    (hc : ContDiffOn ℝ ∞ (coordinates 3 ∘ Y) (O ×ˢ Ioo (-(2*τ)) (2*τ))) :
    ∃ U : Set Param, IsOpen U ∧ closedBall center ρ ⊆ U ∧ U ⊆ O ∧
    ∃ M ≥ (0:ℝ), let C := Real.sqrt (Fintype.card Component)
    (∀ p ∈ U ×ˢ Icc (-τ) τ, inBall r (Y p) ∧ xNorm 4 (Y p) ≤ M) ∧
    (∀ p ∈ U ×ˢ Icc (-τ) τ, ∀ a : Param, ‖a‖ = 1 →
      C * ‖fderiv ℝ (coordinates 3 ∘ Y) p (a,0)‖ ≤ M) ∧
    (∀ p ∈ U ×ˢ Icc (-τ) τ, ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      C * ‖fderiv ℝ (fderiv ℝ (coordinates 3 ∘ Y)) p (b,0) (a,0)‖ ≤ M) := by
  obtain ⟨U, hU, hCover, hClosure, hCompact⟩ :=
    exists_open_between_and_isCompact_closure (isCompact_closedBall center ρ) hO hSub
  let K := closure U ×ˢ Icc (-τ) τ
  let G := O ×ˢ Ioo (-(2*τ)) (2*τ)
  let f := coordinates 3 ∘ Y
  let D₁ := fderiv ℝ f
  let D₂ := fderiv ℝ D₁
  have hUG : U ⊆ O := subset_closure.trans hClosure
  have hKG : K ⊆ G := by
    intro p hp
    exact ⟨hClosure hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hK : IsCompact K := hCompact.prod isCompact_Icc
  have hG : IsOpen G := hO.prod isOpen_Ioo
  have hc₁ : ContDiffOn ℝ ∞ D₁ G := hc.fderiv_of_isOpen hG (by simp)
  have hc₂ : ContDiffOn ℝ ∞ D₂ G := hc₁.fderiv_of_isOpen hG (by simp)
  obtain ⟨B₁,hB₁⟩ := hK.exists_bound_of_continuousOn (f := D₁) (hc₁.continuousOn.mono hKG)
  obtain ⟨B₂,hB₂⟩ := hK.exists_bound_of_continuousOn (f := D₂) (hc₂.continuousOn.mono hKG)
  let C := Real.sqrt (Fintype.card Component)
  let M := max (max δ 0) (C * max B₁ B₂)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hUnit {a : Param} (ha : ‖a‖ = 1) : ‖(a,(0:ℝ))‖ = 1 := by
    change max ‖a‖ ‖(0:ℝ)‖ = 1
    rw [ha, norm_zero, max_eq_left zero_le_one]
  have hUK : U ×ˢ Icc (-τ) τ ⊆ K := Set.prod_mono subset_closure Subset.rfl
  refine ⟨U, hU, hCover, hUG, M, (le_max_right δ 0).trans (le_max_left _ _), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hy, hy₆⟩ := hs p ⟨hUG hp.1,hp.2⟩
    have h₂ := lower_X (by decide : 2 ≤ 6) (hy 6)
    have h₄ := lower_X (by decide : 4 ≤ 6) (hy 6)
    exact ⟨⟨h₂.1, (h₂.2.trans hy₆).trans_lt hδ⟩,
      h₄.2.trans (hy₆.trans ((le_max_left δ 0).trans (le_max_left _ _)))⟩
  · intro p hp a ha
    have hEval : ‖D₁ p (a,0)‖ ≤ ‖D₁ p‖ := by
      simpa only [hUnit ha, mul_one] using (D₁ p).le_opNorm (a,0)
    exact (mul_le_mul_of_nonneg_left
      (hEval.trans ((hB₁ p (hUK hp)).trans (le_max_left _ _))) hC).trans (le_max_right _ _)
  · intro p hp a b ha hb
    have hEval : ‖D₂ p (b,0) (a,0)‖ ≤ ‖D₂ p‖ := by
      simpa only [hUnit ha, hUnit hb, mul_one] using (D₂ p).le_opNorm₂ (b,0) (a,0)
    exact (mul_le_mul_of_nonneg_left
      (hEval.trans ((hB₂ p (hUK hp)).trans (le_max_right _ _))) hC).trans (le_max_right _ _)

end QG.Scalar.Measurements.Stations
