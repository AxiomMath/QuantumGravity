import QG.Scalar.Measurements.Stations.AngularModes.StationAngularRotation
import QG.ScalarModel.ClassicalChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Smooth reciprocal and chart coordinates that agree away from their singular sets. -/

noncomputable section

open Filter QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem stationAngularComplementBump {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 0] (fun _ => 0) ∧
      ∀ t, δ ≤ |t| → c t = 1 := by
  let bump : ContDiffBump (0 : ℝ) := ⟨δ/2, δ, half_pos hδ, half_lt_self hδ⟩
  refine ⟨fun t => 1 - bump t, contDiff_const.sub bump.contDiff, ?_, ?_⟩
  · filter_upwards [bump.eventuallyEq_one] with t ht
    change bump t = 1 at ht
    simp only [ht, sub_self]
  · intro t ht
    have hZero : bump t = 0 := bump.zero_of_le_dist (by
      simpa only [Real.dist_eq, sub_zero] using ht)
    simp only [hZero, sub_zero]

/-- A globally smooth reciprocal that agrees with inversion for `|t| ≥ δ`. -/
theorem stationAngularReciprocal {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ ∀ t, δ ≤ |t| → t * b t = 1 := by
  obtain ⟨c, hc, hZero, hOne⟩ := stationAngularComplementBump hδ
  refine ⟨fun t => c t / t, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst t
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hZero] with s hs
      change c s = 0 at hs
      simp only [hs, zero_div]
    · exact hc.contDiffAt.div contDiffAt_id ht
  · intro t ht
    change t * (c t / t) = 1
    rw [hOne t ht, one_div, mul_inv_cancel₀ (abs_pos.mp (hδ.trans_le ht))]

/-- On a compact subset of the regular chart, height and azimuth each agree
locally with a globally smooth function. -/
theorem stationAngularSmooth {K : Set Space3} (hK : IsCompact K)
    (hs : ∀ x ∈ K, x 0 ≠ 0) :
    ∃ z φ : Function3, ContDiff ℝ ∞ z ∧ ContDiff ℝ ∞ φ ∧
      ∀ x ∈ K, z =ᶠ[𝓝 x] (fun y => stationAngularCoord y 1) ∧
        φ =ᶠ[𝓝 x] (fun y => stationAngularCoord y 2) := by
  let first : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hAbs : Continuous (fun x : Space3 => |x 0|) := first.continuous.abs
  obtain ⟨δ, hδ, hLower⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ K, δ ≤ |x 0| := by
    by_cases hNonempty : K.Nonempty
    · obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hNonempty hAbs.continuousOn
      exact ⟨|x 0|, abs_pos.mpr (hs x hx), fun _ hy => hMin hy⟩
    · exact ⟨1, zero_lt_one, by simp [Set.not_nonempty_iff_eq_empty.mp hNonempty]⟩
  obtain ⟨c, hc, hZero, hOne⟩ := stationAngularComplementBump (half_pos hδ)
  let f (j : Axis) (x : Space3) := c (x 0) * stationAngularCoord x j
  have hcFirst : ContDiff ℝ ∞ (fun x : Space3 => c (x 0)) := hc.comp first.contDiff
  have hSmooth (j : Axis) : ContDiff ℝ ∞ (f j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x 0 = 0
    · have hFirst : Tendsto (fun y : Space3 => y 0) (𝓝 x) (𝓝 (x 0)) := first.continuous.continuousAt
      rw [hx] at hFirst
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hFirst.eventually hZero] with y hy
      change c (y 0) = 0 at hy
      simp only [f, hy, zero_mul]
    · have hCoord : ContDiffAt ℝ ∞ (fun y => stationAngularCoord y j) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x (stationAngularCoord_smooth hx)
      exact hcFirst.contDiffAt.mul hCoord
  refine ⟨f 1, f 2, hSmooth 1, hSmooth 2, fun x hx => ?_⟩
  have hOpen : IsOpen {y : Space3 | δ/2 < |y 0|} := isOpen_lt continuous_const hAbs
  have hNear : {y : Space3 | δ/2 < |y 0|} ∈ 𝓝 x :=
    hOpen.mem_nhds ((half_lt_self hδ).trans_le (hLower x hx))
  have hEq (j : Axis) : f j =ᶠ[𝓝 x] (fun y => stationAngularCoord y j) := by
    filter_upwards [hNear] with y hy
    change δ/2 < |y 0| at hy
    simp only [f, hOne _ hy.le, one_mul]
  exact ⟨hEq 1, hEq 2⟩


end QG.Scalar.Measurements.Stations
