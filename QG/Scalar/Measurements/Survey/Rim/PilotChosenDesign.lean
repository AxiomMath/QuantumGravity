import QG.Canonical.PilotSettings
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A common compact saturation and normalized endpoint bump. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

open Canonical.PilotSettings

set_option autoImplicit false

/-- The smooth endpoint profile is normalized in Lebesgue measure. -/
theorem exists_pilotChosenDesign (rimX : Bool → ℝ) (width offsetFloor : Fin 6 → ℝ)
    (depth sine R : ℝ) (hR : 1 ≤ R) (hRim : ∀ j, 0 < rimX j)
    (hWidth : ∀ i, 0 < width i) (hDepth : 0 < depth) (hSine : 0 < sine) :
    ∃ D : Design, D.rimX = rimX ∧ D.width = width ∧ D.depth = depth ∧
      D.grazingSine = sine ∧ D.saturationRadius = R ∧
      (∀ t, |D.saturation t| ≤ R+1) ∧ (∀ i, offsetFloor i < D.offset i) ∧
      (∀ i, D.bump i = D.bump 0) := by
  let S : ContDiffBump (0 : ℝ) := ⟨R, R+1, by linarith, by linarith⟩
  let B : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let D : Design := {
    rimX := rimX
    rimXPositive := hRim
    saturation := fun t => t * S t
    saturationRadius := R
    saturationLarge := hR
    saturationSmooth := fun _ => contDiff_id.mul S.contDiff
    saturationCompact := S.hasCompactSupport.mul_left
    saturationIdentity := by
      intro t ht
      rw [S.one_of_mem_closedBall (show t ∈ Metric.closedBall 0 S.rIn by simpa [S, Real.dist_eq] using ht),
        mul_one]
    bump := fun _ => B.normed volume
    bumpSmooth := fun _ _ => B.contDiff_normed
    bumpSupport := by
      intro i t ht
      rw [B.tsupport_normed_eq] at ht
      have : |t| ≤ 1 := by simpa [B, Real.dist_eq] using ht
      exact abs_le.mp this
    bumpNonnegative := fun _ t => B.nonneg_normed (μ := volume) t
    bumpUnit := fun _ => B.integral_normed
    width := width
    widthPositive := hWidth
    depth := depth
    depthPositive := hDepth
    grazingSine := sine
    grazingSinePositive := hSine
    offset := fun i => max 0 (offsetFloor i) + 1
    offsetPositive := fun i => by linarith [le_max_left 0 (offsetFloor i)] }
  refine ⟨D, rfl, rfl, rfl, rfl, rfl, ?_, ?_, fun _ => rfl⟩
  · intro t
    change |t * S t| ≤ R+1
    by_cases h : |t| ≤ R+1
    · rw [abs_mul, abs_of_nonneg S.nonneg]
      calc
        |t| * S t ≤ |t| * 1 := mul_le_mul_of_nonneg_left S.le_one (abs_nonneg t)
        _ ≤ R+1 := by rwa [mul_one]
    · have hs : S t = 0 := S.zero_of_le_dist (by
        simpa [S, Real.dist_eq, abs_neg, sub_eq_add_neg] using (le_of_lt (lt_of_not_ge h)))
      simp [hs]
      linarith
  · intro i
    change offsetFloor i < max 0 (offsetFloor i) + 1
    linarith [le_max_right 0 (offsetFloor i)]

/-- Scaling the endpoint profile at resolution `N` preserves its support
bound with the prescribed positive width. -/
theorem pilotChosenEndBump_support (D : Design) {N : ℕ} (hN : 0 < N) (i : Fin 6)
    {C : ℝ} (hC : D.width i < C) :
    tsupport (D.endBump N i) ⊆ Metric.ball 0 (C/N) := by
  have hw : 0 < D.width i / N := div_pos (D.widthPositive i) (Nat.cast_pos.mpr hN)
  have hsubset : tsupport (D.endBump N i) ⊆ Metric.closedBall 0 (D.width i / N) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro t ht
    have hne : D.bump i (t / (D.width i / N)) ≠ 0 := fun hz =>
      ht (by simp [Design.endBump, hz])
    have hb := D.bumpSupport i (subset_closure (s := Function.support (D.bump i)) hne)
    have ht' : |t / (D.width i / N)| ≤ 1 := abs_le.mpr hb
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul] at ht'
    simpa [Real.dist_eq] using ht'
  exact hsubset.trans (Metric.closedBall_subset_ball
    (div_lt_div_of_pos_right hC (Nat.cast_pos.mpr hN)))

end QG.Scalar.Measurements.Stations
