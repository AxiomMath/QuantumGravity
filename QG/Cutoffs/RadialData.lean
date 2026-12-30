import QG.Cutoffs.BoundedNumbers
import QG.Cutoffs.WordCompact
import QG.Cutoffs.Operators
import QG.Cutoffs.Recovery

/-! Fixed-site convergence for the chosen series. Only the finite trial and layer bounds
enter the fixed-site comparison. The independent counts use the local finite stage
estimates on one placement. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {p : Plan c}

structure RadialData (p : Plan c) where
  visits : Visits p
  layers : ∀ a, Layers p a

namespace RadialData
variable (I : RadialData p)

def infinite : InfiniteLaws p where
  law a := (I.visits.install a (I.layers a)).choose
  axes a := (I.visits.install a (I.layers a)).choose_spec.axes
  coord a := (I.visits.install a (I.layers a)).choose_spec.coord

theorem model (a : Site) :
    EntireModel (p.basis a) (I.layers a).radial (I.visits.band a) (I.infinite.law a) :=
  (I.visits.install a (I.layers a)).choose_spec

def operators : SiteOperators p := siteOperators p I.visits.ref I.infinite

abbrev regulator := I.operators.regulator

theorem law (a : Site) : InfiniteLaw I.regulator a :=
  ⟨⟨_,(I.layers a).series.entire (r := I.regulator) (a := a) (I.layers a).jets
    (I.model a).graph⟩,(I.model a).compact⟩

def trials : TrialFamily I.regulator I.visits.schedule :=
  trialFamily p I.infinite I.visits.band I.visits.κ I.visits.Δ I.visits.schedule
    (fun a => (I.model a).phase) I.visits.trial

theorem finiteRuns : FiniteRuns I.regulator I.visits.values := by
  rw [I.visits.finiteEq I.infinite]
  exact Oscillator.finiteRuns _ _ _

theorem finiteEq (a : Site) :
    ∀ᶠ m in degreeTail a p.series, I.regulator.law a (some m) = I.visits.walled a m := by
  refine degreeEventually.mpr ⟨0,fun d _ hd _ w => ?_⟩
  rw [Visits.walled,dite_eq_left hd]
  exact siteLaw_even p I.visits.ref I.infinite a d hd w

theorem limits (a : Site) :
    Trial (I.regulator.law a none) (I.visits.ref a) (I.visits.κ a) (I.visits.Δ a) ∧
    RawConvergence I.regulator a ∧ GroundAt I.regulator a := by
  obtain ⟨_,he⟩ := (I.law a).1
  obtain ⟨hr,hc⟩ := rawOfEntire he
  obtain ⟨ht,hb,hv⟩ := I.trials.limits a hr hc
  exact ⟨ht,⟨hr,hb⟩,hv⟩

theorem bounds (a : Site) : ProductBounds I.regulator a (I.visits.values a) :=
  fun _ u _ hK => I.visits.numberBounds a (I.layers a) u hK

theorem products (a : Site) :
    ∃ Y, AtSite I.regulator I.visits.values a Y :=
  (I.limits a).2.1.products (I.finiteRuns.eventual a) (I.limits a).2.2 (I.bounds a)

def values : LimitValues I.regulator := fun a => (I.products a).choose

theorem atSite (a : Site) : AtSite I.regulator I.visits.values a (I.values a) :=
  (I.products a).choose_spec

theorem degree : DegreeEstimates I.regulator := by
  choose F hF using fun a => (I.law a).1
  exact ⟨⟨F,Geometry.intrinsic_of_entire hF,hF⟩,fun a => (I.law a).2,
    fun a => (I.limits a).2.1.strong,fun a => (I.limits a).2.1.bottom,
    fun a => (I.atSite a).oriented I.finiteRuns⟩

theorem site (a : Site) :
    (I.regulator.law a none).dyn.simple ∧ FixedDegreeLimit I.regulator a :=
  ⟨(I.limits a).1.simple,I.degree.compact a,I.degree.resolvents a,
    I.degree.bottoms a,I.degree.oriented a⟩

theorem normResolvent (a : Site) :
    Tendsto (fun m => resolvent (I.regulator.law a (some m))) (degreeTail a p.series)
      (𝓝 (resolvent (I.regulator.law a none))) := by
  obtain ⟨C,hC,h⟩ := walledNumber (r := I.regulator) (a := a)
    (I.layers a).jets (I.layers a).radial 1
  exact normResolventOfNumber c.quantum (p.coordinates a)
    (I.degree.resolvents a) (I.degree.compact a) hC h

theorem normProjection (a : Site) :
    Tendsto (fun m => groundProjection (I.regulator.law a (some m)).dyn) (degreeTail a p.series)
      (𝓝 (groundProjection (I.regulator.law a none).dyn)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [I.trials.tail a,Metric.tendsto_nhds.mp (I.limits a).2.2 (ε/2) (by positivity)]
    with m ht hm
  exact (projectionDistance ht.1.simple (I.site a).1).trans_lt (by linarith)

variable {C : Continuum c.hbar} {U : Placement I.regulator C} {Z : Values C.H}
    (hz : Runs C.D Z) (T : StageTests I.regulator C U I.visits.values Z)

include hz T in
theorem counts (bg bs : ℕ) :
    Rectangle I.regulator C U bg bs actualLevel ∧
    Rectangle I.regulator C U bg bs (fun _ => none) :=
  rectangles I.trials T I.finiteRuns hz I.atSite (fun a => (I.site a).1) bg bs

def approximation : Construction.Approximation c C where
  plan := p
  operators := I.operators
  place := U
  degree := I.degree
  finite bg bs := (I.counts hz T bg bs).1
  entire bg bs := (I.counts hz T bg bs).2

def fromStages (T : StageTests I.regulator C U I.visits.values Z) (hc : Calibrated C.D Z) :
    Construction.Approximation c C :=
  I.approximation (T.runs I.finiteRuns hc) T

include hz T in
theorem kernels (bg bs : ℕ) :
    Tests (I.regulator.array bg bs actualLevel) C.kernel C.extended ∧
    Tests (I.regulator.array bg bs (fun _ => none)) C.kernel C.extended :=
  testsOfFit (I.approximation hz T).fit bg bs

end RadialData
end QG.Cutoffs
