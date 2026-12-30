import QG.Geometry.Constraints.ConstraintSimilarity
import QG.Geometry.Constraints.WeightedReduction
import Mathlib.Analysis.Analytic.Uniqueness

/-! Continue the spatial symmetry along the radial segment. The norm
of a translation or dilation on the weighted spaces need not be small. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

theorem tt_smul {s : ℕ} {Z : FreeData s} (ht : (readData Z).IsTT) (t : ℝ) :
    (readData (t • Z)).IsTT := by
  have hq : (readData (t • Z)).q = fun i j x => t * (readData Z).q i j x := by
    funext i j x
    exact map_smul (sobEval (s+2) 0 x) t (Z.1.1 i j)
  have hp : (readData (t • Z)).p = fun i j x => t * (readData Z).p i j x := by
    funext i j x
    exact map_smul (sobEval (s+1) 1 x) t (Z.2.1 i j)
  unfold Fields.IsTT
  rw [hq, hp]
  exact ⟨ht.1.scale t, ht.2.scale t⟩

theorem ray_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {v : E} (h : ‖v‖ < r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖t • v‖ < r := by
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) h

private theorem analytic_segment {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {Z : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ f (t • Z)) :
    AnalyticOnNhd ℝ (fun t : ℝ => f (t • Z)) (Icc 0 1) :=
  fun t ht => (h t ht).comp_of_eq ((ContinuousLinearMap.toSpanSingleton ℝ Z).analyticAt t) rfl

namespace SpatialSimilarity

variable (T : SpatialSimilarity) {c : Constants} {Z : FreeData 5}

private theorem solve_near (c : Constants) (ht : (readData Z).IsTT) :
    let S := einsteinGerm c 5
    (fun t : ℝ => S.solve (t • T.rotateData 5 Z)) =ᶠ[𝓝 0]
      fun t => T.rotatePotential 5 (S.solve (t • Z)) := by
  intro S
  obtain ⟨ρ, hρ, he⟩ := S.tt_branch
  have hz (W : FreeData 5) : Tendsto (fun t : ℝ => t • W) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ W)
  have hS : Tendsto S.solve (𝓝 0) (𝓝 0) := S.origin ▸ S.analytic.continuousAt.tendsto
  have hT : Tendsto (T.rotatePotential 5) (𝓝 0) (𝓝 0) :=
    (T.rotatePotential 5).continuous.tendsto' _ _ (map_zero _)
  have hn := (hT.comp (hS.comp (hz Z))).norm.eventually_lt_const (by simpa using hρ)
  filter_upwards [(hz Z).eventually he, (hz (T.rotateData 5 Z)).eventually he, hn]
    with t h0 h1 hs
  have hc := T.constraints (h0 (tt_smul ht t)).2.1
  rw [map_smul] at hc
  exact ((h1 (tt_smul (T.rotateData_tt ht) t)).2.2 _ hs hc).symm

theorem solve_common (c : Constants) (ht : (readData Z).IsTT)
    (ha : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ (einsteinGerm c 5).solve (t • Z))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, AnalyticAt ℝ (einsteinGerm c 5).solve (t • T.rotateData 5 Z)) :
    (einsteinGerm c 5).solve (T.rotateData 5 Z) =
      T.rotatePotential 5 ((einsteinGerm c 5).solve Z) := by
  have h₁ := analytic_segment hb
  have h₂ : AnalyticOnNhd ℝ
      (fun t : ℝ => T.rotatePotential 5 ((einsteinGerm c 5).solve (t • Z))) (Icc 0 1) :=
    fun t h => ((T.rotatePotential 5).analyticAt _).comp (analytic_segment ha t h)
  have he := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (T.solve_near c ht) (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using he

/-- On the common domain of the chart, before any further restriction
for the gauge multipliers. -/
theorem solve_chart {C : Chart c} (h : ChartBounds C) {z : Label}
    (hz : smallData C.radius z) (hz' : smallData C.radius (T.act z)) :
    C.solve (T.act z) = T.potentials (C.solve z) := by
  have ht : (readData (includeLabel 5 z)).IsTT := by rw [readData_include]; exact fields_tt z
  have he := T.solve_common c ht
    (fun _ ht => (h.analytic _ (ray_norm_lt (smallData_include hz) ht)).1)
    (fun _ ht => (h.analytic _ (ray_norm_lt
      (by rw [T.rotateData_label]; exact smallData_include hz') ht)).1)
  rw [T.rotateData_label] at he
  rw [h.solution]
  exact (congrArg readPotential he).trans (T.read_rotatePotential _)

end SpatialSimilarity
end QG.Geometry
