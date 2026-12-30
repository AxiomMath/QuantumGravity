import QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile

/-! Real radial unit functions on the two sides of the physical rest-velocity cut. -/

noncomputable section
open Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame

open private normalized normalized_compact normalized_smooth normalized_unit bump bump_mem
  velocityMeasure_le_volume from QG.Scalar.Scattering.AnnularFrames.CellAnnularProfile

private def restRadialBounds (inside : Bool) : ℝ × ℝ :=
  if inside then (1 / 4, 1 / 2) else (3, 4)

private theorem restRadialBounds_pos (inside : Bool) : 0 < (restRadialBounds inside).1 := by
  cases inside <;> norm_num [restRadialBounds]

private theorem restRadialBounds_lt (inside : Bool) :
    (restRadialBounds inside).1 < (restRadialBounds inside).2 := by
  cases inside <;> norm_num [restRadialBounds]

/-- A real radial unit profile in the ball of radius two or in its
complement, before passing to the velocity `L²` class. -/
def restRadialWindow (inside : Bool) : Space3 → ℝ :=
  normalized (restRadialBounds inside).1 (restRadialBounds inside).2

theorem restRadialWindow_radial (inside : Bool) {u v : Space3} (h : ‖u‖ = ‖v‖) :
    restRadialWindow inside u = restRadialWindow inside v := by
  simp only [restRadialWindow, normalized, bump, h]

theorem restRadialWindow_support (inside : Bool) {u : Space3}
    (hu : restRadialWindow inside u ≠ 0) : ‖u‖ < 2 ↔ inside = true := by
  have hn : bump (restRadialBounds inside).1 (restRadialBounds inside).2 u ≠ 0 :=
    (mul_ne_zero_iff.mp hu).2
  have hr := bump_mem (restRadialBounds_pos inside) (restRadialBounds_lt inside) hn
  cases inside with
  | false =>
    have h : (3 : ℝ) < ‖u‖ := hr.1
    simp [show ¬‖u‖ < 2 by linarith]
  | true =>
    have h : ‖u‖ < 1 / 2 := hr.2
    simp [show ‖u‖ < 2 by linarith]

theorem restRadialWindow_integral (inside : Bool) :
    (∫ u, restRadialWindow inside u ^ 2 ∂velocityMeasure) = 1 :=
  normalized_unit (restRadialBounds_pos inside) (restRadialBounds_lt inside)

theorem restRadialWindow_memLp (inside : Bool) : MemLp (restRadialWindow inside) 2 velocityMeasure := by
  have hc : Continuous (restRadialWindow inside) :=
    (normalized_smooth (restRadialBounds inside).1 (restRadialBounds inside).2 0).continuous
  have hs : HasCompactSupport (restRadialWindow inside) :=
    normalized_compact (restRadialBounds_pos inside) (restRadialBounds_lt inside)
  have h : MemLp (restRadialWindow inside) 2 volume := hc.memLp_of_hasCompactSupport hs
  exact h.mono_measure velocityMeasure_le_volume

theorem restRadialWindow_rotation (inside : Bool) (R : Space3 ≃ₗᵢ[ℝ] Space3) (u : Space3) :
    restRadialWindow inside (R u) = restRadialWindow inside u :=
  restRadialWindow_radial inside (R.norm_map u)

theorem restRadialWindow_reversal (inside : Bool) (u : Space3) :
    restRadialWindow inside (-u) = restRadialWindow inside u :=
  restRadialWindow_radial inside (norm_neg u)

end QG.Scalar.Scattering.AnnularFrame
