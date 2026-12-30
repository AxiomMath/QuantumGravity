import QG.Witness.TestedPlan

/-! Fix the continuum and its column values before choosing the bands,
registration and series. Retain all three when assembling a solution. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Witness
open ScalarModel Construction QG.Approximation Cutoffs Boson

structure MatchedPlan (c : Constants) (P : WeightedAxes) (C : Continuum c.hbar)
    (Z : Values C.H) (m : ℕ → ℕ) where
  runs : Runs C.D Z
  lists : TestLists
  selection : Selected c P Z lists
  blocks : TestedSeries c P selection.bands selection.request m

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {m : ℕ → ℕ} {M : Identification completedHilbert}

theorem matchedPlan (hp : Interpolates P c) (hz : Runs C.D Z) (h : ∃ F, Prepares c P Z F)
    (m : ℕ → ℕ) : Nonempty (MatchedPlan c P C Z m) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨S⟩ := hF.select
  obtain ⟨b⟩ := hp.tested S.bands S.request m
  exact ⟨hz,F,S,b⟩

namespace MatchedPlan
variable (p : MatchedPlan c P C Z m)

def approximation : Construction.Approximation c C :=
  p.blocks.data.approximation p.runs (p.selection.stages p.blocks)

theorem compared :
    p.blocks.chosen.Matches C Z ∧
      FullFit p.blocks.data.regulator C (p.selection.placement p.blocks) ∧
      (∀ a, SiteLimits p.blocks.data.regulator a ∧ p.blocks.chosen.Bottom a none) ∧
      ∀ g s, AllLevels p.blocks.data.regulator C (p.selection.placement p.blocks) g s ∧
        Tests (levelArray p.blocks.data.regulator g s) C.kernel C.extended :=
  ⟨p.selection.matchesBlocks p.blocks,p.selection.fit p.blocks p.runs,
    fun a => ⟨p.blocks.chosen.limits a,p.blocks.chosen.entire a⟩,
    fun g s => let h := p.selection.allLevels p.blocks p.runs g s
      ⟨h,h.simultaneous.2.2.2.2⟩⟩

def inputs (p : MatchedPlan c P (Boson.continuum c) (Boson.values c) m) : ElementaryInputs c :=
  (elementaryBoundary c).withFit p.approximation

end MatchedPlan

abbrev FreePlan (c : Constants) (P : WeightedAxes) (m : ℕ → ℕ) :=
  MatchedPlan c P (Boson.continuum c) (Boson.values c) m

abbrev CutPlan (h : MapLaws (elementaryBoundary c) M) (P : WeightedAxes) (m : ℕ → ℕ) :=
  MatchedPlan c P (h.onCut.continuum (Boson.cutPowerCore c)) (prescribedActions h.onCut).values m

def MapLaws.install (h : MapLaws (elementaryBoundary c) M) (p : CutPlan h P m)
    (o : OperatingData completedHilbert) : Realized c :=
  h.realized (Boson.cutPowerCore c) p.approximation o

def AllComparisons (x : Realized c) : Prop :=
  FullFit x.Q.cutoff x.C x.Q.embed ∧ installedArrays x ∧ BothTests x ∧ MixedCounts x ∧
    (∀ a, SiteLimits x.Q.cutoff a) ∧
    ∀ g s, Tests (levelArray x.Q.cutoff g s) x.C.kernel x.C.extended ∧
      Tendsto (fun i : LevelSetting g s x.Q.cutoff.series.threshold =>
        (x.Q.cutoff.law (site i.setting) i.level).bottom)
        (levelGrid g s x.Q.cutoff.series.threshold).tail (𝓝 0)

theorem AllComparisons.waits {x : Realized c} (h : AllComparisons x) (g s : ℕ) :
    WaitLimits (levelArray x.Q.cutoff g s) x.C (fun i => x.Q.embed (site i.setting)) := by
  have hl := (allLevelsOfFit h.1 g s).simultaneous.2.2.1
  exact fun z t => Recognition.includedColumn hl.products hl.grounds [.wait t,.disp z]

theorem MatchedPlan.comparisons (p : MatchedPlan c P C Z m) {x : Realized c}
    (eq : x.Q.cutoff = p.blocks.data.regulator) (fit : FullFit x.Q.cutoff x.C x.Q.embed) :
    AllComparisons x := by
  refine ⟨fit,installedOfLimits (fun g s => (fit.finite g s).2.1),testsOfFit fit,
    mixedOfFit fit,?_,fun g s => ⟨(allLevelsOfFit fit g s).simultaneous.2.2.2.2,?_⟩⟩
  · rw [eq]
    exact p.blocks.chosen.limits
  rw [eq]
  exact p.selection.bottoms p.blocks g s

end QG.Witness
