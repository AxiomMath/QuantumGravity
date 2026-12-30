import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientGerm
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCoefficientSeries

/-! Weighted periodic Fourier witnesses for the actual finite ADM coefficients. -/

noncomputable section
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

theorem fluxCoefficient_substitution (s : ℕ) (c : Constants) (i j : RateIndex) :
    HasModeSubstitution s
      (fun z => rateEntry c (perturbValues (valueCoordinateMap z)) i j - rateEntry c flatValues i j) :=
  analyticMode_substitution s (analyticAt_indexedFluxCoefficient c i j)

theorem valueCoefficient_substitution (s : ℕ) (c : Constants) (l : AuxiliarySlot) (i j : RateIndex) :
    HasModeSubstitution s (fun z => rateEntryVariation c (perturbValues (valueCoordinateMap z)) l i j) :=
  analyticMode_substitution s (analyticAt_indexedValueCoefficient c l i j)

abbrev RateCoefficientIndex := (RateIndex × RateIndex) ⊕ (AuxiliarySlot × RateIndex × RateIndex)

def rateCoefficient (c : Constants) : RateCoefficientIndex → (ValueIndex → ℝ) → ℝ
  | .inl (i, j), z => rateEntry c (perturbValues (valueCoordinateMap z)) i j - rateEntry c flatValues i j
  | .inr (l, i, j), z => rateEntryVariation c (perturbValues (valueCoordinateMap z)) l i j

theorem rateCoefficient_substitutions (s : ℕ) (c : Constants) :
    ∃ r : ℝ≥0, 0 < r ∧ ∃ K : ℝ≥0∞, K < ∞ ∧ ∃ a : RateCoefficientIndex → TaylorWord ValueIndex → ℝ,
      ∀ j, ModeSubstitutionAt s (rateCoefficient c j) r K (a j) := by
  apply finiteAnalyticMode_substitution
  rintro (⟨i, j⟩ | ⟨l, i, j⟩)
  · exact analyticAt_indexedFluxCoefficient c i j
  · exact analyticAt_indexedValueCoefficient c l i j

end QG.Scalar.Geometry.AuxiliaryPrice
