import QG.Scalar.Scattering.Trees.Expansion.FastTreeClock

/-! A cut between any two of the three arrows, including at
either end. The remaining free phase uses the difference of dates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Fields

/-- All words from two incident to three outgoing legs with exactly
three cubic operations and one intermediate occupation. -/
def FastTreeDecay (c : Constants) (D : RareGapCut) (a r s : ℕ → ℝ)
    (U : ℕ → Sector 2) (V : ℕ → Sector 3) : Prop :=
  ∀ {m d e : ℕ}, d+e = 3 → ∀ {v : ℕ → Unit → Sector m} {w : ℕ → Unit → Sector 3},
    FastTreeWalk c D (fun j _ => labTimedSector (r j) (U j)) d v →
    FastTreeWalk c D (fun j b => labTimedSector (s j-r j) (v j b)) e w →
    Tendsto (fun j => sectorInner (labTimedSector (s j) (V j)) (w j ()) /
      (a j : ℂ)^3) atTop (𝓝 0)

end QG.Scalar.Scattering
