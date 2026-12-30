import QG.Scalar.Measurements.Survey.Estimation.PilotGrid
import Mathlib.Data.Prod.Lex

/-! Exact minimization on the admissible part of the pilot grid. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private def gridScore (objective : P.box → ℝ) (u : P.box) : ℝ ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (objective u, toLex u.val)

private theorem gridMinimizer_exists (grid : Finset P.box) (inside : P.box → Prop)
    (objective : P.box → ℝ) (anchor : ↥grid) (hAnchor : inside anchor.val) :
    ∃ u : ↥grid, inside u.val ∧
      ∀ v ∈ grid, inside v → gridScore objective u.val ≤ gridScore objective v := by
  obtain ⟨u, hu, hMin⟩ := (grid.filter inside).exists_min_image (gridScore objective)
    ⟨anchor.val, Finset.mem_filter.mpr ⟨anchor.property, hAnchor⟩⟩
  exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2,
    fun v hv hi => hMin v (Finset.mem_filter.mpr ⟨hv, hi⟩)⟩

/-- Among all objective minimizers, take the first in the fixed lexicographic
order of the two real parameters. An admissible anchor supplies nonemptiness. -/
def pilotGridMinimizer (grid : Finset P.box) (inside : P.box → Prop) (objective : P.box → ℝ)
    (anchor : ↥grid) (hAnchor : inside anchor.val) : ↥grid :=
  (gridMinimizer_exists grid inside objective anchor hAnchor).choose

theorem pilotGridMinimizer_spec (grid : Finset P.box) (inside : P.box → Prop)
    (objective : P.box → ℝ) (anchor : ↥grid) (hAnchor : inside anchor.val) :
    let u := (pilotGridMinimizer grid inside objective anchor hAnchor).val
    inside u ∧ ∀ v ∈ grid, inside v → objective u ≤ objective v ∧
      (objective u = objective v → toLex u.val ≤ toLex v.val) := by
  dsimp only [pilotGridMinimizer]
  obtain ⟨hInside, hMin⟩ := (gridMinimizer_exists grid inside objective anchor hAnchor).choose_spec
  exact ⟨hInside, fun v hv hi => Prod.Lex.toLex_le_toLex'.mp (hMin v hv hi)⟩

end QG.Scalar.Measurements.Stations
