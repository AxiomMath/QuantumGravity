import QG.Approximation.Regulators.MatrixTest
import QG.Geometry.Constraints.EinsteinChart

/-! One chart, one pair of axes and one protected coefficient sequence. The bounds in
`sp:I:ct:action` hold at every fixed site from its enlarged threshold, uniformly in the
wall. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : BlockTests} {m : ℕ → ℕ}

structure ChosenSeries (c : Constants) (P : WeightedAxes) (L : Bands) (t : BlockTests)
    (m : ℕ → ℕ) where
  degrees : Degrees
  series : Series
  built : Built (L.permanent c) P (einsteinChart c) t m degrees series
  walls : WallFits (p := solvedPlan P (einsteinChart c) series) degrees
    (L.permanent c).ref series.wall
  cost : ∀ (A : Counts) d, Even d → degrees.J A.index ≤ d → ∀ w : Wall,
    w.val * series.wall d * radialCeiling c.hbar (A.g+A.s) (d/2+1) d < Cutoffs.dyadic d

namespace ChosenSeries

variable (b : ChosenSeries c P L t m)

abbrev plan := solvedPlan P (einsteinChart c) b.series

def visits : Cutoffs.Visits b.plan := b.built.padded.visits b.walls

theorem finite (s : Site) (j : ℕ) (hs : InBox j s) (d : ℕ) (hd : Even d)
    (hi : b.degrees.J (max (counts s).index j) ≤ d) (w : Wall) :
    let v := refVector (p := b.plan) (L.permanent c).ref s
    let A := atDegree b.plan (refVector (L.permanent c).ref) s d hd w
    let g := (L.permanent c).ref s
    A.bottom ∈ Set.Icc g.κ g.limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn v‖ ^ 2 ∧
    0 < (⟪v,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ u y, Graph A.dyn.energy.operator u y → ⟪u,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * g.Δ / 8) * ‖u‖ ^ 2 ≤ (⟪u,y⟫_ℂ).re :=
  b.built.padded.finite_ground b.walls s j hs d hd hi w

theorem of_tests (hi : Interpolates P c)
    (h : CanCompare (L.permanent c) P (einsteinChart c) t) (m : ℕ → ℕ) :
    Nonempty (ChosenSeries c P L t m) := by
  obtain ⟨q,β,hb,hw,hc⟩ := series_walls hi h m
  exact ⟨q,β,hb,hw,hc⟩

end ChosenSeries

/-- The geometric and finite ground construction is unconditional for any permanent
bands. Additional word tests can use the same induction via ChosenSeries.of_tests. -/
theorem geometric_series (c : Constants) :
    ∃ P, Interpolates P c ∧ ∀ L m, Nonempty (ChosenSeries c P L vacant m) := by
  obtain ⟨P,h⟩ := interpolating_axes c
  exact ⟨P,h,fun L m => ChosenSeries.of_tests h ((L.refit c).vacant P (einsteinChart c)) m⟩

end QG.Approximation
