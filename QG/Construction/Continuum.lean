import QG.Construction.Comparison
import QG.Approximation.GramKernels.CalibratedLists
import QG.Approximation.Regulators.ShapedInterpolation

/-! Theorem 2. The placement and the entire-level regulator are selected together, before
either of the two independent count limits. -/

noncomputable section
namespace QG.Construction
open ScalarModel QG.Approximation QG.Witness QG.Boson

theorem freeGrams (c : Constants) :
    GramSupply c (Boson.continuum c) completedSectors := by
  obtain ⟨P,hp⟩ := interpolating_axes c
  obtain ⟨l,prices,_⟩ := (free_matrices c).choose_spec
  exact ⟨P,(free_matrices c).choose,l,hp,prices,fun j _ {_} => free_simulates c P j⟩

/-- Keep the particular blocks. The all-site norm limits and the
polarized tests with mixed level choices use their regulator. -/
theorem constructedAt (c : Constants) :
    ∃ (b : ChosenBlocks c) (x : Realized c),
      x.Q.cutoff = b.data.regulator ∧ x.Q.cutoff.chart = Geometry.einsteinChart c ∧
      ElementaryPoint x ∧ FullFit x.Q.cutoff x.C x.Q.embed ∧ BothTests x ∧ MixedCounts x ∧
      (∀ bg bs, Cutoffs.AllLevels x.Q.cutoff x.C x.Q.embed bg bs) ∧
      ∀ a : Site, SiteLimits x.Q.cutoff a ∧ b.Bottom a none := by
  obtain ⟨b,h⟩ := blocksOfGrams (Boson.parity c) (Boson.runs c) (freeGrams c)
  obtain ⟨x,eq,point,fit,tests,mixed,limits⟩ := atBlocks b h
  exact ⟨b,x,eq,congrArg Regulator.chart eq,point,fit,tests,mixed,
    Cutoffs.allLevelsOfFit fit,limits⟩

theorem elementary : QG.ScalarModel.Elementary := by
  intro c
  obtain ⟨_,x,_,_,point,fit,_⟩ := constructedAt c
  exact ⟨x,point,fit⟩

end QG.Construction
