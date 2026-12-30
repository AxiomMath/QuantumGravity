import QG.Scalar.Scattering.Radial.RadialMotionCore

/-! Radial motion of the localizer specified by the canonical strong sum. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Recognition
open Scattering (RadialMotion)
open Scattering.FittedRoundedSymmetry (bounded_real_commutes)
open private realSymbol_borel schedule_sq_partial spectralBounded_zero
  from QG.Scalar.Fields.Occupation.LocalizerSum

set_option autoImplicit false

/-- A radial motion preserving the rounded-energy events and the active
distance events preserves the full localizer. -/
theorem lineLocalizer_motion {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
    (g : Guard.Cut x s J) (G : Op x.H) (loc : Guard.localizer g G) (M : RadialMotion)
    (rounded : ∀ E, MeasurableSet E → Function.Commute (g.a.P E) (M.act x))
    (dist : ∀ j ≥ s.floor, ∀ L, Guard.distance g j L →
      ∀ E, MeasurableSet E → Function.Commute (L.P E) (M.act x)) :
    Function.Commute G (M.act x) := by
  obtain ⟨_, _, _, q, hq, L, hL, hSum⟩ := loc
  let U := M.realAction x
  let Z := g.a.bounded (fun e => (↑(s.lowχ e ^ 2) : ℂ))
  let W (j : ℕ) := g.a.bounded (fun e => (↑(s.χ j e ^ 2) : ℂ))
  let B (j : ℕ) := (L j).bounded (fun t => (↑(1 - q ((r j) ^ (1 / 256 : ℝ) * t)) : ℂ))
  have hRounded (E : Set ℝ) (hE : MeasurableSet E) : Function.Commute (g.a.P E) U := by
    intro v
    simpa only [U, M.realAction_apply x] using rounded E hE v
  have hZ : Function.Commute Z U := by
    apply bounded_real_commutes U g.a hRounded
    apply realSymbol_borel ((s.inactive.2.1 0).continuous.measurable.pow_const 2)
    intro e
    exact ⟨sq_nonneg _, by simpa only [Finset.sum_empty, add_zero] using schedule_sq_partial s ∅ e⟩
  have hPiece (j : ℕ) : Function.Commute (fun v => W j (B j v)) U := by
    by_cases hj : s.floor ≤ j
    · have hW : Function.Commute (W j) U := by
        apply bounded_real_commutes U g.a hRounded
        apply realSymbol_borel (((s.support j).1 0).continuous.measurable.pow_const 2)
        intro e
        exact ⟨sq_nonneg _, (le_add_of_nonneg_left (sq_nonneg (s.lowχ e))).trans
          (by simpa only [Finset.sum_singleton] using schedule_sq_partial s {j} e)⟩
      have hDist (E : Set ℝ) (hE : MeasurableSet E) : Function.Commute ((L j).P E) U := by
        intro v
        simpa only [U, M.realAction_apply x] using dist j hj (L j) (hL j hj) E hE v
      have hB : Function.Commute (B j) U := by
        apply bounded_real_commutes U (L j) hDist
        apply realSymbol_borel
        · exact measurable_const.sub
            ((hq.2.1 0).continuous.measurable.comp (measurable_const.mul measurable_id))
        · intro t
          obtain ⟨h₀, h₁⟩ := Fields.step_bounds hq ((r j) ^ (1 / 256 : ℝ) * t)
          exact ⟨sub_nonneg.mpr h₁, sub_le_self 1 h₀⟩
      exact hW.comp_left hB
    · have hZero : W j = 0 := by
        unfold W
        rw [s.inactive.1 j (lt_of_not_ge hj)]
        simp only [Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero]
        exact spectralBounded_zero g.a
      intro v
      simp only [hZero, zero_apply, map_zero]
  have hStrong (v : x.H.E) : HasSum (fun j => W j (B j v)) (G v - Z v) := hSum v
  intro v
  have hMapped := (hStrong v).mapL U.toContinuousLinearEquiv.toContinuousLinearMap
  have h := (hStrong (U v)).unique (hMapped.congr_fun fun j => hPiece j v)
  change G (U v) - Z (U v) = U (G v - Z v) at h
  rw [map_sub, ← hZ v, sub_left_inj] at h
  simpa only [U, M.realAction_apply x] using h

end QG.Scalar.Integration.RegisteredClockBlocks
