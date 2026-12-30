import QG.Cutoffs.LevelMatching

/-! Both count rectangles from the fixed comparison. The calibration
test needs only single waits of single displaced vacua. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction QG.Approximation

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} {C : Continuum c.hbar} {U : SitePlacement C.H} {Z : Values C.H}

namespace BandMatch

variable (h : BandMatch c P L U Z) (b : TestedSeries c P L t m) (ht : Exhausts t)
include h b ht

theorem runs (hc : Calibrated C.D Z) : Runs C.D Z :=
  ((matchVisits b ht).mp h 1 1).runs (F := b.data.regulator.array 1 1 actualLevel)
    (fun i => (testedData b).finiteRuns (site i) i.degree i.even i.later _) hc

theorem fit (hz : Runs C.D Z) :
    FullFit b.data.regulator C U := (fromBand b ht hz h).fit

theorem rectangles (hz : Runs C.D Z) (g s : ℕ) :
    Rectangle b.data.regulator C U g s actualLevel ∧
    Rectangle b.data.regulator C U g s (fun _ => none) :=
  ⟨(fromBand b ht hz h).finite g s,(fromBand b ht hz h).entire g s⟩

omit b ht

/-- The precision and even the derivative floor may be chosen
after matching the reference matrices. -/
theorem construct (hz : Runs C.D Z) (hp : Interpolates P c) (m : ℕ → ℕ)
    (t : Counts → Demand) (ht : Exhausts t) :
    ∃ b : TestedSeries c P L t m, FullFit b.data.regulator C U ∧
      (∀ a, FixedDegreeLimit b.data.regulator a ∧ GroundAt b.data.regulator a) ∧
      ∀ g s, AllLevels b.data.regulator C U g s ∧
        Tests (levelArray b.data.regulator g s) C.kernel C.extended := by
  obtain ⟨b⟩ := hp.tested L t m
  let I := testedData b
  have hf := h.fit b ht hz
  exact ⟨b,hf,fun a => ⟨(I.site a).2,(I.limits a).2.2⟩,fun g s =>
    let ha := allLevelsOfFit hf g s
    ⟨ha,ha.simultaneous.2.2.2.2⟩⟩

def approximation (h : BandMatch c P L U Z) (hp : Interpolates P c) (m : ℕ → ℕ)
    (hz : Runs C.D Z) :
    Construction.Approximation c C :=
  fromBand (hp.tested L fullDemand m).some fullExhausts hz h

end BandMatch
end QG.Cutoffs
