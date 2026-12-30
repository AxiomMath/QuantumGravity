import QG.Witness.RectangularStatic
import QG.Witness.Einstein
import QG.Cutoffs.PaddedData
import QG.Cutoffs.JointLimit

/-! The direct construction on the solved chart at fixed c. The plan and the trial line are
fixed before either placement test. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Construction Cutoffs QG.Approximation

structure PaddedPlan (c : Constants) where
  axes : WeightedAxes
  series : Series
  degrees : Degrees
  ref : References (einsteinPlan c axes series)
  padding : PaddedData (einsteinPlan c axes series) degrees ref

variable {c : Constants}

namespace PaddedPlan
variable (p : PaddedPlan c)

abbrev plan := einsteinPlan c p.axes p.series
abbrev data := p.padding.direct
abbrev regulator := p.data.regulator
abbrev visits := p.data.visits

def Bottom (a : Site) (l : Level) : Prop :=
  let A := p.regulator.law a l
  let v := refVector p.ref a
  A.bottom ∈ Set.Icc (p.ref a).κ (p.ref a).limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖groundProjection A.dyn v‖ ^ 2 ∧
    0 < (⟪v,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ u y, Graph A.dyn.energy.operator u y → ⟪u,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * (p.ref a).Δ / 8) * ‖u‖ ^ 2 ≤ (⟪u,y⟫_ℂ).re

theorem finite (a : Site) (j : ℕ) (ha : QG.Approximation.InBox j a) (d : ℕ) (hd : Even d)
    (hi : p.degrees.J (max (counts a).index j) ≤ d) (w : Wall) :
    p.Bottom a (some (d,w)) := by
  have he : p.regulator.law a (some (d,w)) =
      Oscillator.atDegree p.plan (refVector p.ref) a d hd w :=
    Oscillator.siteLaw_even p.plan (refVector p.ref) _ a d hd w
  rw [Bottom,he]
  exact p.padding.stages.finite_ground p.padding.wall a j ha d hd hi w

theorem entire (a : Site) : p.Bottom a none := p.padding.ground a

theorem limits (a : Site) : SiteLimits p.regulator a :=
  ⟨(p.data.site a).2,(p.data.limits a).2.2,(p.data.site a).1,
    p.data.normResolvent a,p.data.normProjection a⟩

variable {C : Continuum c.hbar} {Z : Values C.H} {U : Placement p.regulator C}

def placed (hz : Runs C.D Z) (h : placedLimit p.regulator C U p.visits.values Z) :
    Construction.Approximation c C :=
  p.data.fromLimit (U := U) hz h

theorem iffPlaced (hz : Runs C.D Z) : placedLimit p.regulator C U p.visits.values Z ↔
    FullFit p.regulator C U :=
  ⟨fun h => (p.placed hz h).fit,placedOfFit p.data.finiteRuns hz⟩

theorem iffFit (hz : Runs C.D Z) :
    RectangularStatic p.regulator C p.visits.values ↔ ∃ V, FullFit p.regulator C V :=
  (rectangularIff p.data.finiteRuns hz).trans (exists_congr fun _ => p.iffPlaced hz)

end PaddedPlan

namespace ChosenBlocks
variable (b : ChosenBlocks c)

def direct : PaddedPlan c :=
  ⟨b.axes,b.series,b.degrees,b.ref,⟨b.padded,b.wall,b.prices⟩⟩

theorem sameRegulator : b.direct.regulator = b.data.regulator := rfl

end ChosenBlocks
end QG.Witness
