import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Uniform interval cutoffs for a finite atomless measure on the real line. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

set_option autoImplicit false

/-- A finite atomless measure has small tails outside a compact interval and
uniformly small mass on every closed interval of sufficiently short length. -/
theorem visible_interval_mesh (μ : Measure ℝ) [IsFiniteMeasure μ]
    (h : ∀ b : ℝ, μ {b} = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ R > (0 : ℝ),
      μ (Icc (-R) R)ᶜ < ε ∧ ∀ z, μ (Icc z (z + 2 * δ)) < ε := by
  have hTail : Tendsto (fun R : ℝ => μ (Icc (-R) R)ᶜ) atTop (𝓝 0) := by
    have hTight : IsTightMeasureSet {μ} := isTightMeasureSet_singleton
    simpa [Real.closedBall_eq_Icc] using
      tendsto_measure_compl_closedBall_of_isTightMeasureSet hTight (0 : ℝ)
  obtain ⟨R, hR, hTailR⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hTail.eventually_lt_const hε)).exists
  have hLocal (b : ℝ) : ∃ r > (0 : ℝ), μ (Metric.ball b r) < ε := by
    have hLimit := tendsto_measure_Icc_nhdsWithin_right' μ b
    rw [h b] at hLimit
    have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r, hr, hSmall⟩ := (hPos.and (hLimit.eventually_lt_const hε)).exists
    refine ⟨r, hr, (measure_mono ?_).trans_lt hSmall⟩
    rw [Real.ball_eq_Ioo]
    exact Ioo_subset_Icc_self
  choose r hr hSmall using hLocal
  have hCover : Icc (-R) R ⊆ ⋃ b, Metric.ball b (r b) :=
    fun b _ => mem_iUnion.mpr ⟨b, Metric.mem_ball_self (hr b)⟩
  obtain ⟨ρ, hρ, hBallCover⟩ :=
    lebesgue_number_lemma_of_metric isCompact_Icc (fun _ => Metric.isOpen_ball) hCover
  refine ⟨ρ / 4, by linarith, R, hR, hTailR, fun z => ?_⟩
  by_cases hHit : (Icc z (z + 2 * (ρ / 4)) ∩ Icc (-R) R).Nonempty
  · obtain ⟨x, hx, hxR⟩ := hHit
    obtain ⟨b, hb⟩ := hBallCover x hxR
    refine (measure_mono (Subset.trans ?_ hb)).trans_lt (hSmall b)
    rw [Real.ball_eq_Ioo]
    intro y hy
    exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  · exact (measure_mono (fun x hx hxR => hHit ⟨x, hx, hxR⟩)).trans_lt hTailR

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
