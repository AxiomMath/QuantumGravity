import QG.Construction.Regulation
import QG.Construction.Forms
import QG.Construction.Bounded
import QG.Construction.Inputs
import QG.Recognition.Criterion
import QG.ScalarModel.Realization

/-! From the compact column estimates to the full comparison. No registration is selected
during this argument. -/

noncomputable section
open Filter
namespace QG.Construction
open ScalarModel Recognition

theorem comparisonOfColumns {hbar : ℝ} {A : Arrays hbar} {C : Continuum hbar}
    {U : ∀ i, Unitary (A.H i) C.H}
    (h : UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D U) :
    IsLimit A C (asIso U) ∧ FiniteInputs A C (asIso U) := by
  have hc : ColumnLimits A.net C.D.S U := columnLimitsOfUniformColumns (A := A) (C := C) h
  have hf := formLimitsOfUniformColumns (A := A) (C := C) h
  have hp : Products A C (asIso U) := allProducts hc
  have hg : GroundLimits A C (asIso U) := physicalGround hc
  exact ⟨limitOfColumns hc (tailsOfForms hp hg hf), finiteInputsOfProducts hp⟩

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {U : Placement r C}

theorem Rectangle.limits {bg bs : ℕ} {level : Setting bg bs r.series.threshold → Level}
    (a : Rectangle r C U bg bs level) : CountLimits r C U bg bs level := by
  let A := r.array bg bs level
  have columns : UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D
      (fun i => U (site i)) :=
    fun n w w' d d' K hK ε hε => Setting.eventually_removal.mpr
      (a.columns n w w' d d' K hK ε hε)
  obtain ⟨h, f⟩ := comparisonOfColumns (A := A) (C := C) columns
  exact ⟨Setting.eventually_removal.mpr a.simple, h, f, columns⟩

theorem fullFitOfEstimates (proj : ProjectionControl r) (degree : DegreeEstimates r)
    (finite : ∀ bg bs, Rectangle r C U bg bs actualLevel)
    (entire : ∀ bg bs, Rectangle r C U bg bs (fun _ => none)) :
    FullFit r C U where
  finite bg bs := (finite bg bs).limits
  iterated := ⟨degree.symbols, fun a => ⟨degree.compact a, degree.resolvents a,
    degree.bottoms a, degree.oriented a⟩, fun bg bs => (entire bg bs).limits⟩
  projections := proj

/-- Both limits use the same C and both of its specified kernels. -/
theorem testsOfFit (h : FullFit r C U) (bg bs : ℕ) :
    Tests (r.array bg bs actualLevel) C.kernel C.extended ∧
    Tests (r.array bg bs (fun _ => none)) C.kernel C.extended :=
  ⟨necessity _ C _ (h.finite bg bs).2.1, necessity _ C _ (h.iterated.2.2 bg bs).2.1⟩

theorem scalarContinuumOfFit {x : Realized c} (h : FullFit x.Q.cutoff x.C x.Q.embed) :
    ScalarContinuum x :=
  ⟨h, fun bg bs => (testsOfFit h bg bs).1⟩

/-- 16(i) requires a new fit at the final assignment, including the two
graph estimates in Assigned. Neither map is replaced by the elementary one. -/
theorem assignedContinuum {x : Realized c} {f : Factors x} (a : Assigned x f)
    (h : FullFit x.Q.cutoff x.C x.Q.embed) :
    Assigned x f ∧ ScalarContinuum x :=
  ⟨a, scalarContinuumOfFit h⟩

end QG.Construction
