import QG.Approximation.Regulators.MatchedBlocks
import QG.Approximation.FiniteNets.PricedLists
import QG.Construction.Stages

/-! One comparison on the equal-time columns suffices for the two
independent limits. The chosen continuum enters before list selection. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Construction
open ScalarModel QG.Approximation QG.Witness QG.Boson

/-- A positive stage tests all the indicated signed orthonormal lines.
The axes and the exhausting lists are common to the stages. -/
def GramSupply (c : Constants) (C : Continuum c.hbar) (S : Sectors C.H) : Prop :=
  ∃ (P : WeightedAxes) (L : LabelLists) (l : ℕ → ℕ),
    Interpolates P c ∧ PricedLists (c := c) C.D L l ∧
    ∀ j : ℕ, 0 < j → ∀ {k} (d : Levels k) (v : Fin k → C.H.E), Orthonormal ℂ v →
      (∀ i, v i ∈ admissible C.D S (d.sign i)) → Simulates c P (current C.D) L j d v

/-- Select the permanent bands, the series and one placement before
either shape bound, all degrees and the entire wall interval. -/
theorem blocksOfGrams {c : Constants} {C : Continuum c.hbar} {S : Sectors C.H}
    {Z : Cutoffs.Values C.H} (a : LetterSymmetries S C.D.S) (hz : Cutoffs.Runs C.D Z)
    (h : GramSupply c C S) : ∃ b : ChosenBlocks c, b.Matches C Z := by
  obtain ⟨P,L,l,hP,prices,hs⟩ := h
  have prepared := prepares_from_grams (continuum_dimension (c := c) P C)
    (prices.matrix a hz) hs
  obtain ⟨_,b,matched⟩ := prepared.matched (C := C) hP id
  exact ⟨b.chosen,matched⟩

theorem elementaryOfGrams
    (h : ∀ c, GramSupply c (Boson.continuum c) Boson.completedSectors) : Elementary :=
  elementaryOfPaddedComparison fun c => blocksOfGrams (Boson.parity c) (Boson.runs c) (h c)

end QG.Construction
