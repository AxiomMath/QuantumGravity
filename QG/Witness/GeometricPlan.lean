import QG.Approximation.Regulators.ChosenSeries
import QG.Witness.RadialPlan

/-! The geometric series, operator laws and the whole fixed-site
conclusion are available before asking for a count comparison. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction QG.Approximation

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : BlockTests} {m : ℕ → ℕ}

def ofSeries (s : ChosenSeries c P L t m) : PaddedPlan c :=
  ⟨P,s.series,s.degrees,(L.permanent c).ref,⟨s.built.padded,s.walls,s.built.prices⟩⟩

namespace PaddedPlan
variable (p : PaddedPlan c)

def AllSites : Prop :=
  DegreeEstimates p.regulator ∧ ∀ a : Site, SiteLimits p.regulator a ∧ p.Bottom a none ∧
    ∀ j, InBox j a → ∀ d, Even d →
      p.degrees.J (max (counts a).index j) ≤ d → ∀ w, p.Bottom a (some (d,w))

theorem allSites : p.AllSites :=
  ⟨p.data.degree,fun a => ⟨p.limits a,p.entire a,p.finite a⟩⟩

end PaddedPlan

/-- One pair of axes chosen at c supports any two independently
specified band families. Extra tests are imposed in the induction
before selecting the series. -/
theorem geometricPlans (c : Constants) :
    ∃ P, Interpolates P c ∧
      (∀ L m, ∃ s : ChosenSeries c P L vacant m, (ofSeries s).AllSites) ∧
      ∀ L t m, CanCompare (Bands.permanent L c) P (Geometry.einsteinChart c) t →
        ∃ s : ChosenSeries c P L t m, (ofSeries s).AllSites ∧
          ∀ i, Performs t P (Geometry.einsteinChart c) s.series i
            (s.degrees.J i) (s.degrees.J (i+1)) := by
  obtain ⟨P,h,hv⟩ := geometric_series c
  refine ⟨P,h,fun L m => ?_,fun L t m ht => ?_⟩
  · obtain ⟨s⟩ := hv L m
    exact ⟨s,(ofSeries s).allSites⟩
  obtain ⟨s⟩ := ChosenSeries.of_tests (L := L) h ht m
  exact ⟨s,(ofSeries s).allSites,s.built.tests⟩

theorem fixedSuppliers (c : Constants) :
    ∃ p : PaddedPlan c, p.regulator.chart = Geometry.einsteinChart c ∧ p.AllSites := by
  obtain ⟨_,_,h,_⟩ := geometricPlans c
  obtain ⟨s,hs⟩ := h ⟨BandList.idle,fun _ => 1,fun _ => one_pos⟩ (fun i => 2*i)
  exact ⟨ofSeries s,rfl,hs⟩

end QG.Witness
