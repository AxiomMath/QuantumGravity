import QG.Approximation.Regulators.MatchedBlocks
import QG.Witness.AtPadded
import QG.Witness.GeometricPlan

/-! The tested series supplies all fields of the block construction before a choice of
continuum. Both realizations use its exact law. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction QG.Approximation Cutoffs

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand} {m : ℕ → ℕ}

theorem testedPlans (c : Constants) :
    ∃ P, Interpolates P c ∧ ∀ L t m, ∃ b : TestedSeries c P L t m,
      b.chosen.data = b.data ∧ b.chosen.direct = ofSeries b.toChosenSeries ∧
      b.chosen.direct.AllSites ∧ DegreeEstimates b.chosen.data.regulator ∧
      ∀ k, Nonempty (NumberTests b.chosen.data.fixed k) := by
  obtain ⟨P,hp,hb⟩ := tested_series c
  refine ⟨P,hp,fun L t m => ?_⟩
  obtain ⟨b⟩ := hb L t m
  exact ⟨b,rfl,rfl,b.chosen.direct.allSites,b.degree,fun k => ⟨b.number k⟩⟩

variable (b : TestedSeries c P L t m) {C : Continuum c.hbar} {Z : Values C.H}

theorem testedIff (hz : Runs C.D Z) (U : Placement b.data.regulator C) :
    placedLimit b.data.regulator C U b.visits.values Z ↔ FullFit b.data.regulator C U :=
  b.chosen.direct.iffPlaced hz

def testedFit (hz : Runs C.D Z) {U : Placement b.data.regulator C}
    (h : placedLimit b.data.regulator C U b.visits.values Z) : Construction.Approximation c C :=
  b.chosen.direct.placed hz h

theorem testedAt {U : Placement b.data.regulator C} (hz : Runs C.D Z)
    (T : StageTests b.data.regulator C U b.visits.values Z) :
    b.chosen.Matches C Z ∧
      FullFit b.data.regulator C U ∧ (∀ a, SiteLimits b.data.regulator a) ∧
      ∀ g s, Tests (levelArray b.data.regulator g s) C.kernel C.extended :=
  let fit := (testedIff b hz U).mp T.uniform
  ⟨⟨U,⟨T⟩⟩,fit,b.chosen.limits,fun g s => (allLevelsOfFit fit g s).simultaneous.2.2.2.2⟩

end QG.Witness
