import QG.Witness.RadialPlan
import QG.Witness.PhysicalColumns

/-! Three finite count tests for one placement on the radial construction. The endpoints
here use the original degree threshold. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction Cutoffs Boson

variable {c : Constants} {C : Continuum c.hbar} {Z : Values C.H}
    {m : Identification completedHilbert}

namespace PaddedPlan
variable (p : PaddedPlan c)

def StaticFit (B : Unitary completedHilbert completedHilbert) : Prop :=
  CompatibleGrounds p.regulator ∧ CountBounds p.regulator p.visits.values ∧
    ∃ f : ℕ → Label, DenseRange f ∧ ∀ g s j k, let A := p.regulator.array g s actualLevel
      Tendsto (fun i => inversePair (A.osc i).dyn (f j) (f k))
        A.grid.tail (𝓝 (fockEntry c B (f j) (f k)))

theorem criterion {B : Unitary completedHilbert completedHilbert}
    (he : ∀ u v, inversePair C.D u v = fockEntry c B u v) :
    p.StaticFit B ↔ RectangularStatic p.regulator C p.visits.values := by
  simp only [StaticFit,RectangularStatic,InversePairs,he]

theorem freeIff :
    p.StaticFit freeMap ↔ ∃ U, FullFit p.regulator (Boson.continuum c) U :=
  (p.criterion (C := Boson.continuum c) (freeEntry c)).trans (p.iffFit (Boson.runs c))

theorem cutIff (h : MapLaws (elementaryBoundary c) m) :
    p.StaticFit (m.field.trans m.spectral) ↔
      ∃ U, FullFit p.regulator (h.onCut.continuum (Boson.cutPowerCore c)) U :=
  let r := (prescribedActions h.onCut).runs
  (p.criterion (C := h.onCut.continuum (Boson.cutPowerCore c)) h.cutEntry).trans (p.iffFit r)

theorem physicalIff (h : MapLaws (elementaryBoundary c) m) :
    p.StaticFit (m.field.trans m.spectral) ↔
      ∃ U, FullFit p.regulator (h.continuum (Boson.cutPowerCore c)) U :=
  let r := (prescribedActions h).runs
  (p.criterion (C := h.continuum (Boson.cutPowerCore c)) h.physicalEntry).trans (p.iffFit r)

theorem stage {B : Unitary completedHilbert completedHilbert}
    (he : ∀ u v, inversePair C.D u v = fockEntry c B u v)
    (hz : Runs C.D Z) {U : Placement p.regulator C}
    (T : StageTests p.regulator C U p.visits.values Z) : p.StaticFit B :=
  (p.criterion (C := C) he).mpr (placedLimit.static p.data.finiteRuns hz T.uniform)

def freeFit (a : p.StaticFit freeMap) : Construction.Approximation c (Boson.continuum c) :=
  let t := (p.criterion (C := Boson.continuum c) (freeEntry c)).mp a
  p.placed (Boson.runs c) (t.select p.data.finiteRuns (Boson.runs c)).choose_spec

def cutFit (h : MapLaws (elementaryBoundary c) m) (a : p.StaticFit (m.field.trans m.spectral)) :
    Construction.Approximation c (h.onCut.continuum (Boson.cutPowerCore c)) :=
  let r := (prescribedActions h.onCut).runs
  let t := (p.criterion (C := h.onCut.continuum (Boson.cutPowerCore c)) h.cutEntry).mp a
  p.placed r (t.select p.data.finiteRuns r).choose_spec

end PaddedPlan
end QG.Witness
