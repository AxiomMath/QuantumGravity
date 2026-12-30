import QG.Witness.Einstein
import QG.Cutoffs.LevelGrid

/-! Theorem 2 with the Einstein chart, chosen stages, both comparisons and the realized
Fock boundary. -/

noncomputable section
namespace QG.Construction
open ScalarModel QG.Approximation QG.Geometry QG.Witness

/-- The chart and common axes can be chosen before the two shape boxes.
Every series on this plan has compatible Taylor prefixes at each site. -/
theorem plans (c : Constants) (b : Series) :
    ∃ p : Plan c, p.chart = einsteinChart c ∧ p.series = b ∧
      ∀ a : Site, ∃ L : ℕ → SymbolPoly (a.g + a.s),
        (∀ d, Jet p.chart p.series (p.basis a) d (L d)) ∧
        ∀ d D, d ≤ D → L d <+: L D := by
  obtain ⟨D⟩ := direction_exists
  obtain ⟨axes, _⟩ := WeightedAxes.exists_for D
  exact ⟨einsteinPlan c axes b, rfl, rfl, fun a => einstein_jets c b (axes.basis a)⟩

/-- Retain the regulator of the chosen blocks when extracting the
realization. The two tests and all admissible mixed selections have
the same placement and the all-site limits refer to this regulator. -/
theorem atBlocks {c : Constants} (b : ChosenBlocks c)
    (h : b.Matches (Boson.continuum c) (Boson.values c)) :
    ∃ x : Realized c, x.Q.cutoff = b.data.regulator ∧ ElementaryPoint x ∧
      FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧ MixedCounts x ∧
      ∀ a : Site, SiteLimits x.Q.cutoff a ∧ b.Bottom a none := by
  obtain ⟨I, eq⟩ := b.free h
  obtain ⟨point, fit, tests, mixed, limits, _⟩ := I.result
  exact ⟨I.inputs.witness, eq, point, fit, tests, mixed, fun a => ⟨limits a, b.entire a⟩⟩

theorem elementaryOfPaddedComparison
    (h : ∀ c, ∃ b : ChosenBlocks c, b.Matches (Boson.continuum c) (Boson.values c)) :
    Elementary :=
  theoremTwo (finiteOfBlocks h)

/-- The Einstein plan. The finite visits, the wall and the layer prices determine the
entire law used in both rectangles. The placement is chosen once for all subsequent degree
selections. -/
def PaddedSupply : Prop :=
  ∀ c : Constants, ∃ (F : WeightedAxes) (b : Series) (q : Degrees)
    (r : References (einsteinPlan c F b)) (D : Cutoffs.PaddedData (einsteinPlan c F b) q r)
    (U : Placement D.direct.regulator (Boson.continuum c)),
    Nonempty (Cutoffs.StageTests D.direct.regulator (Boson.continuum c) U D.visits.values
      (Boson.values c))

theorem atStages {c : Constants} {p : Plan c} {q : Degrees} {r : References p}
    (D : Cutoffs.PaddedData p q r) {U : Placement D.direct.regulator (Boson.continuum c)}
    (h : Cutoffs.StageTests D.direct.regulator (Boson.continuum c) U D.visits.values
      (Boson.values c)) :
    let I := (Boson.elementaryBoundary c).withFit (D.direct.approximation (Boson.runs c) h)
    let x := I.witness
    x.Q.cutoff = D.direct.regulator ∧ ElementaryPoint x ∧
      FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧
      (∀ bg bs, Cutoffs.AllLevels x.Q.cutoff x.C x.Q.embed bg bs) ∧
      (∀ a : Site, SiteLimits x.Q.cutoff a) ∧ (∀ a v, x.Q.embed a v = U a v) := by
  intro I x
  obtain ⟨point,fit⟩ := I.realizes
  exact ⟨rfl,point,fit,testsOfFit fit,Cutoffs.allLevelsOfFit fit,fun a =>
    ⟨(D.direct.site a).2,(D.direct.limits a).2.2,(D.direct.site a).1,
      D.direct.normResolvent a,D.direct.normProjection a⟩,fun _ _ => rfl⟩

theorem elementaryOfRadialStages (h : PaddedSupply) : Elementary := by
  intro c
  obtain ⟨_,_,_,_,D,_,⟨T⟩⟩ := h c
  obtain ⟨_,point,fit,_⟩ := atStages D T
  exact ⟨_,point,fit⟩

end QG.Construction
