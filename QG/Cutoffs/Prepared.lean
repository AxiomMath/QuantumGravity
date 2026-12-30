import QG.Cutoffs.ArrivalLimits
import QG.Cutoffs.BandFit
import QG.Cutoffs.CountCharge
import QG.Cutoffs.SelectedLimits

/-! One band family and one site placement before asking for any
derivative floors or graph tolerances. The comparison covers the
original count and degree filters of every resulting series. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation Construction

variable {c : Constants} {P : WeightedAxes} {C : Continuum c.hbar} {Z : Values C.H}
    {F : TestLists} {t : Counts → Demand} {m : ℕ → ℕ}

def preparedApproximation (S : Selected c P Z F) (b : TestedSeries c P S.bands t m)
    (ht : Exhausts t) (hz : Runs C.D Z) : Construction.Approximation c C :=
  fromBand b ht hz (selectedMatch S)

theorem preparedFits (hp : Interpolates P c) (h : Prepares c P Z F) (hz : Runs C.D Z) :
    ∃ S : Selected c P Z F, BandMatch c P S.bands S.here Z ∧
      ExhaustsGraphs S.request ∧ ∀ t, Exhausts t → ∀ m,
      ∃ b : TestedSeries c P S.bands t m,
        let R := b.data.regulator
        FullFit R C S.here ∧
        (∀ a, FixedDegreeLimit R a ∧ GroundAt R a ∧ (R.law a none).dyn.simple) ∧
        ∀ g s, let A := levelArray R g s
        AllLevels R C S.here g s ∧ Tests A C.kernel C.extended ∧
        Tendsto (fun i => (A.osc i).bottom) A.grid.tail (𝓝 0) ∧
        ∀ v : WordTest, ∀ ε > 0, ∀ᶠ i in Setting.removal g s b.series.threshold,
          ∀ l l', allowedAt b.series.threshold (site i) l →
            allowedAt b.series.threshold (site i) l' →
            Charge c.quantum (coordinates (i.g+i.s)) v (outcome (R.law (site i) l))
              (outcome (R.law (site i) l')) ε := by
  obtain ⟨S⟩ := h.select
  refine ⟨S,selectedMatch S,selectedDemand S,fun t ht m => ?_⟩
  obtain ⟨b,hb,hs,hl⟩ := (selectedMatch S).construct hz hp m t ht
  refine ⟨b,hb,fun a => ⟨(hs a).1,(hs a).2,((testedData b).site a).1⟩,fun g s =>
    ⟨(hl g s).1,(hl g s).2,chosenBottom b.toChosenSeries g s
      ((selectedScale S).comp countsLimit),?_⟩⟩
  intro v ε he
  filter_upwards [countLevels b g s v he] with i hi l l' hu hu'
  exact hi l l' hu hu' v ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩

end QG.Cutoffs
