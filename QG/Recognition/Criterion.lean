import QG.Recognition.Continuum
import QG.Recognition.FormLimits
import QG.Recognition.Recovery

/-! Theorem 1 · The limit for a specified family of unitaries is useful separately in fixed
constructions. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {J : ∀ i, Unitary (A.H i) C.H}

theorem limitOfColumns (hc : ColumnLimits A.net C.D.S J) (ht : CoherentTails A) :
    IsLimit A C (asIso J) :=
  ⟨physicalGround hc, allProducts hc, formsOfTails (allProducts hc) (physicalGround hc) ht,
    compareEnergy hc⟩

/-- A test for a prescribed onto family and an already specified continuum.
Only convergence on a dense list of columns is needed in addition to the
scalar comparisons. In particular J can be fixed before degree and wall. -/
theorem fixedIff : IsLimit A C (asIso J) ↔
    K1 A.net C.kernel ∧ CoherentTails A ∧
      ∃ u : ℕ → Words, u 0 = [] ∧ MatchesList A.net C.D.S J u := by
  constructor
  · intro h
    let := arraySeparable A
    obtain ⟨u, hz, hu⟩ := denseWords C.D.S C.strong (waitContinuous C)
    exact ⟨necessaryK1 h, (necessaryK3 h).1, u, hz, hu,
      fun n => includedColumn h.products h.grounds (u n)⟩
  rintro ⟨h, ht, _, _, hu⟩
  exact limitOfColumns (columnLimits C.strong (waitContinuous C) h hu) ht

theorem ontoChoice (A : Arrays hbar) : OntoChoice A := by
  intro k l h
  obtain ⟨C, J, hk, hl, hc⟩ := continuumOfTests h
  exact ⟨C, asIso J, hk, hl, limitOfColumns hc h.energy.1, fun i => (J i).surjective⟩

theorem sufficiency (A : Arrays hbar) : Sufficiency A := sufficientOfOnto A (ontoChoice A)

theorem criterion : QG.ScalarModel.Criterion :=
  fun hbar _ => ⟨fun A => ⟨necessity A, sufficiency A, ontoChoice A⟩, uniqueAtKernel hbar⟩

theorem recognitionIff (hp : 0 < hbar) (A : Arrays hbar) :
    HasLimit A ↔ ∃ k l, Tests A k l :=
  ScalarModel.criterionIff criterion hp A

/-- Both kernels are prescribed, including all contexts of the spatial translations. -/
theorem prescribedIff (A : Arrays hbar) (k : Gram Label) (l : Extension) :
    Tests A k l ↔ ∃ (C : Continuum hbar) (J : Identifications A C),
      C.kernel = k ∧ C.extended = l ∧ IsLimit A C J ∧ ∀ i, Function.Surjective (J i) := by
  refine ⟨ontoChoice A k l, ?_⟩
  rintro ⟨C, J, rfl, rfl, h, _⟩
  exact necessity A C J h

end QG.Recognition
