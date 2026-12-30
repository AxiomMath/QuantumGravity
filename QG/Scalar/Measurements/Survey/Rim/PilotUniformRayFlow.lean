import QG.Scalar.Measurements.Area.Focusing.AreaFocusingFiniteLocalFlow
import Mathlib.Topology.MetricSpace.Thickening

/-! A common local existence interval and launch neighborhood on a compact set. -/

noncomputable section
open Filter Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem pilotCompact_localFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [FiniteDimensional ℝ E] {U X : Set E} (hU : IsOpen U) (hX : IsCompact X)
    (hInside : X ⊆ U) {f : E → E} (hf : ContDiffOn ℝ 1 f U) :
    ∃ ε > (0 : ℝ), ∀ x ∈ X, ∀ a ∈ ball x ε, ∃ v : ℝ → E,
      v 0 = a ∧ ∀ t ∈ Ioo (-ε) ε, v t ∈ U ∧ HasDerivAt v (f (v t)) t := by
  let Good (s : ℝ) (x : E) := ∀ a ∈ ball x s, ∃ v : ℝ → E,
    v 0 = a ∧ ∀ t ∈ Ioo (-s) s, v t ∈ U ∧ HasDerivAt v (f (v t)) t
  have hGood : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ X, Good s x := by
    apply hX.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨r,hr,Φ,_,hInit,hODE⟩ := QG.Scalar.Laboratory.exists_contDiff_local_flow
      (by decide : 1 ≤ (1 : ℕ)) hU hf (hInside hx)
    filter_upwards [ball_mem_nhds ((0 : ℝ),x) (half_pos hr)] with w hw
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hw
    have hs : w.1 < r / 2 := (le_abs_self _).trans_lt hw.1
    intro a ha
    have hNear : a ∈ ball x r := by
      rw [mem_ball] at ha ⊢
      linarith [dist_triangle a w.2 x, hw.2]
    refine ⟨fun t => Φ (a,t), hInit a hNear, fun t ht => hODE a hNear t ?_⟩
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨δ,hδ,hδG⟩ := Metric.eventually_nhds_iff.mp hGood
  refine ⟨δ / 2, half_pos hδ, hδG ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- A compact transverse section has a common open box margin. -/
theorem pilotCompact_sectionBox {E F : Type*} [MetricSpace E] [MetricSpace F]
    {X : Set E} (hX : IsCompact X) {U : Set (E × F)} (hU : IsOpen U)
    (a : F) (hInside : ∀ x ∈ X, (x,a) ∈ U) :
    ∃ ε > (0 : ℝ), X ×ˢ closedBall a ε ⊆ U := by
  have hC : IsCompact (X ×ˢ ({a} : Set F)) := hX.prod isCompact_singleton
  obtain ⟨ε,hε,hBox⟩ := hC.exists_thickening_subset_open hU
    (by rintro ⟨x,y⟩ ⟨hx,hy⟩; have hy' : y = a := hy; subst y; exact hInside x hx)
  refine ⟨ε / 2,half_pos hε,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  apply hBox
  refine mem_thickening_iff.mpr ⟨(x,a),⟨hx,rfl⟩,?_⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact (mem_closedBall.mp hy).trans_lt (half_lt_self hε)

end QG.Scalar.Measurements.Stations
