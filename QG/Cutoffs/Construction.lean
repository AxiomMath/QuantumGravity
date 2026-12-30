import QG.Cutoffs.FiniteTests
import QG.Cutoffs.Number

/-! Steps (i)–(iii) of the comparison for the chosen family. The inputs on the oscillator
side are exclusively estimates of finite polynomials and products. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c}

structure FiniteData (p : Plan c) where
  visits : Visits p
  layers : ∀ a, Layers p a
  bounds : FiniteBlocks visits visits.values

namespace FiniteData
variable (I : FiniteData p)

def infinite : InfiniteLaws p where
  law a := (I.bounds.install a (I.layers a)).choose
  axes a := (I.bounds.install a (I.layers a)).choose_spec.axes
  coord a := (I.bounds.install a (I.layers a)).choose_spec.coord

theorem model (a : Site) :
    EntireModel (p.basis a) (I.layers a).radial (I.visits.band a) (I.infinite.law a) :=
  (I.bounds.install a (I.layers a)).choose_spec

def operators : SiteOperators p := siteOperators p I.visits.ref I.infinite

abbrev regulator := I.operators.regulator

theorem law (a : Site) : InfiniteLaw I.regulator a :=
  ⟨⟨_,(I.layers a).series.entire (r := I.regulator) (a := a) (I.layers a).jets
    (I.model a).graph⟩,(I.model a).compact⟩

def fixed : FixedTests I.regulator where
  schedule := I.visits.schedule
  trials := trialFamily p I.infinite I.visits.band I.visits.κ I.visits.Δ I.visits.schedule
    (fun a => (I.model a).phase) I.visits.trial
  finite := I.visits.values
  runs := by
    rw [I.visits.finiteEq I.infinite]
    exact finiteRuns _ _ _
  blocks := I.bounds.onSites I.infinite

theorem degree : DegreeEstimates I.regulator := I.fixed.degree I.law

theorem site (a : Site) :
    (I.regulator.law a none).dyn.simple ∧ FixedDegreeLimit I.regulator a ∧
    AtSite I.regulator I.visits.values a (I.fixed.blocks.limit a) :=
  I.fixed.atSite I.law a

theorem trial (a : Site) :
    Trial (I.regulator.law a none) (I.visits.ref a) (I.visits.κ a) (I.visits.Δ a) := by
  obtain ⟨_,h⟩ := (I.law a).1
  obtain ⟨hr,hc⟩ := rawOfEntire h
  exact (I.fixed.trials.limits a hr hc).1

variable {C : Continuum c.hbar} {U : Placement I.regulator C} {Z : Values C.H}
    (hz : Runs C.D Z) (T : StageTests I.regulator C U I.visits.values Z)

def estimates : Estimates I.regulator C U := ⟨I.fixed,Z,hz,T⟩

/-- One placement is fixed before both count limits, for the
specified continuum at precisely this coupling. -/
def approximation : Construction.Approximation c C :=
  (I.estimates hz T).approximation I.law

include hz T in
theorem fit : FullFit I.regulator C U := (I.approximation hz T).fit

include hz T in
theorem kernels (bg bs : ℕ) :
    Tests (I.regulator.array bg bs actualLevel) C.kernel C.extended ∧
    Tests (I.regulator.array bg bs (fun _ => none)) C.kernel C.extended :=
  testsOfFit (I.fit hz T) bg bs

end FiniteData

namespace Visits
variable (V : Visits p)

def images (k : ℕ) : WallValues p := fun a m n l =>
  if hd : Even m.1 then (V.smooth a m.1 hd m.2 n l k).choose else fun _ => 0

theorem number (a : Site) (d : ℕ) (hd : Even d) (w : Wall) (k n : ℕ) (l : Mixed n) :
    Continuous (V.images k a (d,w) n l) ∧
    ∀ z, Graph (numberOp c.quantum (p.coordinates a) k)
      (V.values a (d,w) n l z) (V.images k a (d,w) n l z) := by
  rw [images, dite_eq_left hd]
  exact (V.smooth a d hd w n l k).choose_spec

end Visits

/-- At order k the only extra estimate is on differences of actual
finite products in that number graph. -/
def FiniteData.number (I : FiniteData p) {k : ℕ}
    (G : FiniteBlocks I.visits (I.visits.images k)) : NumberTests I.fixed k where
  images := I.visits.images k
  blocks := G.onSites I.infinite
  graph a := degreeEventually.mpr ⟨0,fun d _ hd _ w n l =>
    (I.visits.number a d hd w k n l).2⟩
  regular a := degreeEventually.mpr ⟨0,fun d _ hd _ w n l _ _ =>
    (I.visits.number a d hd w k n l).1.continuousOn⟩

end QG.Cutoffs
