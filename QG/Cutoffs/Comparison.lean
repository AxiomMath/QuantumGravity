import QG.Cutoffs.Core
import QG.Cutoffs.OutputGraphs
import QG.Construction.Elementary

/-! Comparison at the prescribed continuum. The input test lists involve
only finite degrees. The remaining operator construction is sitewise. -/

noncomputable section
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants}

structure FixedTests (r : Regulator c) where
  schedule : Schedule r.series
  trials : TrialFamily r schedule
  finite : FiniteValues r
  runs : FiniteRuns r finite
  blocks : BlockTests r schedule finite

structure Estimates (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    extends FixedTests r where
  target : Values C.H
  continuum : Runs C.D target
  stages : StageTests r C U finite target

def InfiniteLaw (r : Regulator c) (a : Site) : Prop :=
  (∃ f, EntireSymbol r a f) ∧ IsCompactOperator (resolvent (r.law a none))

namespace FixedTests

variable {r : Regulator c} (E : FixedTests r) (h : ∀ a, InfiniteLaw r a)

include h in
theorem atSite (a : Site) :
    (r.law a none).dyn.simple ∧ FixedDegreeLimit r a ∧
    AtSite r E.finite a (E.blocks.limit a) := by
  obtain ⟨⟨_,hs⟩,hc⟩ := h a
  obtain ⟨hr,hi⟩ := rawOfEntire hs
  obtain ⟨simple,hb,hy⟩ := E.trials.atSite E.blocks E.runs a hr hi
  exact ⟨simple,⟨hc,hr,hb,hy.oriented E.runs⟩,hy⟩

include E h in
theorem degree : DegreeEstimates r := by
  choose F hF using fun a => (h a).1
  have hl (a) := (E.atSite h a).2.1
  exact ⟨⟨F, Geometry.intrinsic_of_entire hF, hF⟩,
    fun a => (hl a).1, fun a => (hl a).2.1, fun a => (hl a).2.2.1, fun a => (hl a).2.2.2⟩

end FixedTests

namespace Estimates

variable {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}
    (E : Estimates r C U) (h : ∀ a, InfiniteLaw r a)

include E h in
theorem counts (bg bs : ℕ) :
    Rectangle r C U bg bs actualLevel ∧ Rectangle r C U bg bs (fun _ => none) :=
  rectangles E.trials E.stages E.runs E.continuum
    (fun a => (E.atSite h a).2.2) (fun a => (E.atSite h a).1) bg bs

/-- The plan fixes coordinates, oscillator laws and one placement before
either order of removal. Both rectangles have the original quantifiers. -/
def approximation {p : Plan c} {O : SiteOperators p} {V : Placement O.regulator C}
    (data : Estimates O.regulator C V) (law : ∀ a, InfiniteLaw O.regulator a) :
    Construction.Approximation c C where
  plan := p
  operators := O
  place := V
  degree := data.degree law
  finite g s := (data.counts law g s).1
  entire g s := (data.counts law g s).2

theorem tests {p : Plan c} {O : SiteOperators p} {V : Placement O.regulator C}
    (data : Estimates O.regulator C V) (law : ∀ a, InfiniteLaw O.regulator a) (bg bs : ℕ) :
    Tests (O.regulator.array bg bs actualLevel) C.kernel C.extended ∧
    Tests (O.regulator.array bg bs (fun _ => none)) C.kernel C.extended :=
  testsOfFit (data.approximation law).fit bg bs

/-- A pointwise choice of either infinite degree or any admitted even
degree and strength has one count threshold. The same placement is used
for both alternatives at each site. -/
theorem selected (bg bs : ℕ) (L : Setting bg bs r.series.threshold → Level)
    (hl : ∀ i, L i = none ∨ ∃ d w, Even d ∧ r.series.threshold i.g i.s ≤ d ∧
      L i = some (d,w)) (data : Estimates r C U) (law : ∀ a, InfiniteLaw r a) :
    Rectangle r C U bg bs L := by
  obtain ⟨hf,hi⟩ := data.counts law bg bs
  constructor
  · obtain ⟨N,hN⟩ := hf.simple
    refine ⟨N, fun i hg hs => ?_⟩
    rcases hl i with he | ⟨d,w,hd,ht,he⟩
    · rw [he]
      exact (data.atSite law _).1
    · rw [he]
      exact hN {i with degree := d, wall := w, even := hd, later := ht} hg hs
  · intro n w v d e K hK ε hε
    obtain ⟨M,hM⟩ := hf.columns n w v d e K hK ε hε
    obtain ⟨N,hN⟩ := hi.columns n w v d e K hK ε hε
    refine ⟨max M N, fun i hg hs z hz => ?_⟩
    rcases hl i with he | ⟨j,t,hj,ht,he⟩
    · rw [he]
      exact hN i ((le_max_right _ _).trans hg) ((le_max_right _ _).trans hs) z hz
    · rw [he]
      exact hM {i with degree := j, wall := t, even := hj, later := ht}
        ((le_max_left _ _).trans hg) ((le_max_left _ _).trans hs) z hz

end Estimates
end QG.Cutoffs
