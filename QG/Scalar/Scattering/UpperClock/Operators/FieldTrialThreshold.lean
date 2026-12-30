import QG.Scalar.Scattering.UpperClock.Operators.FieldComparisonFit

/-! A single interior polar threshold works at both time ends. Keep
the physical fit at every other admissible threshold as well. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay UpperClock LogMass

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
  {d : Design c M} {ϑ : Cutoff} {V : CellReserve.Data x M ϑ}

def FittedFieldAction (F : Fit d V) : Prop :=
  ∀ out, FieldAction out (fieldFamilies x) (fieldFittedTarget V) (unitaryOp F.map)

theorem exists_fieldTrialThreshold (C : CellReserve.Blocks M) (hres : 1 ≤ C.Eres)
    {A : CellRegion.Data x d.windows C.a C.trialPower} {E : Spectral x.H Four}
    (hcell : ∀ j out, FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell E M j))
    (hany : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ F : Fit d (physicalReserveData x C ϑ hres),
      F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α ∧ FittedCountBound F) :
    ∃ α₀ ∈ Ioo (1/3 : ℝ) (2/3), ∀ α ∈ Ioo (0 : ℝ) 1,
      ∃ F : Fit d (physicalReserveData x C ϑ hres), F.region = A ∧
        PhysicalFittedMatch F α ∧ FittedCountBound F ∧ (α = α₀ → FittedFieldAction F) := by
  obtain ⟨α₀, hα₀, G, hGA, _, hmatch, hcount, hact⟩ :=
    exists_fieldComparisonFit d C ϑ hres A E hcell hany
  refine ⟨α₀, hα₀, fun α hα => ?_⟩
  by_cases he : α = α₀
  · subst α
    exact ⟨G, hGA, hmatch, hcount, fun _ => hact⟩
  obtain ⟨F, hFA, _, hmatch', hcount'⟩ := hany α hα
  exact ⟨F, hFA, hmatch', hcount', fun eq => (he eq).elim⟩

end QG.Scalar.Scattering
