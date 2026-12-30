import QG.Scalar.Scattering.UpperClock.Operators.FieldPolarThreshold
import QG.Scalar.Scattering.UpperClock.Operators.FieldFittedSum
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinPhysicalFit

/-! Select a physical fit whose class polar preserves the field closure at both ends. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Recognition
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Canonical QG.Canonical.RadialDelay QG.Canonical.UpperClock
open QG.Scalar.Integration (upperCountClass)

open private countProjection projection_mul fitted_cell_projection
  fitted_reduces_class fitted_reduces_cell fitted_reduces_freeCell class_reduces_freeCell
  from QG.Scalar.Integration.SlowRows.RegisteredUpperFit
set_option autoImplicit false

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
  {d : Design c M} {V : CellReserve.Data x M ϑ}

/-- The fixed region and fine spectrum give the same pair of class projections for
every fit. Choose a single threshold for their polars at both signed ends. -/
theorem exists_fieldPhysicalThreshold
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower)
    (E : Spectral x.H Four)
    (hcell : ∀ j out, FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedCell E M j))
    (hany : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ F : Fit d V,
      F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α ∧ FittedCountBound F) :
    ∃ α ∈ Ioo (1/3 : ℝ) (2/3), ∃ F : Fit d V,
      F.region = A ∧ F.flat = E ∧ PhysicalFittedMatch F α ∧ FittedCountBound F ∧
      ∀ j m,
        let T := fittedProjection d V F.region * upperCountClass x V.blocks j m *
          fittedCell F.flat M j
        let U := fittedProjection d V F.region * upperCountClass x V.blocks j m *
          cellProjection x M j
        ∃ (hT : CellFrame.IsProjection T) (hU : CellFrame.IsProjection U), ∀ out,
          FieldAction out (fieldFamilies x) (fieldFamilies x) (fittedPartial T U hT hU α) := by
  obtain ⟨F₀, hRegion₀, hFlat₀, hMatch₀, _⟩ :=
    hany (1/2) (by constructor <;> norm_num)
  let T (i : ℕ × Option ℕ) := fittedProjection d V A * upperCountClass x V.blocks i.1 i.2 *
    fittedCell E M i.1
  let U (i : ℕ × Option ℕ) := fittedProjection d V A * upperCountClass x V.blocks i.1 i.2 *
    cellProjection x M i.1
  have hCarrier : F₀.X = fittedProjection d V A := by
    rw [hMatch₀.carrier, hRegion₀]
  have hClass (j : ℕ) (m : Option ℕ) :=
    projection_mul F₀.projection (countProjection x V.blocks j m) (fitted_reduces_class F₀ j m)
  have hT (i : ℕ × Option ℕ) : CellFrame.IsProjection (T i) := by
    have h := projection_mul (hClass i.1 i.2) (fitted_cell_projection F₀.flat i.1)
      ((fitted_reduces_cell F₀ i.1).mul_left (hMatch₀.count i.1 i.2))
    rw [hCarrier, hFlat₀] at h
    exact h
  have hU (i : ℕ × Option ℕ) : CellFrame.IsProjection (U i) := by
    have h := projection_mul (hClass i.1 i.2)
      ⟨cellProjection_selfAdjoint x M i.1, cellProjection_idempotent x M i.1⟩
      ((fitted_reduces_freeCell F₀ i.1).mul_left (class_reduces_freeCell x V.blocks i.1 i.2))
    rw [hCarrier] at h
    exact h
  have hAT (i : ℕ × Option ℕ) (out : Bool) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (T i) :=
    ((fieldFittedProjection d V A out).mul (fieldUpperCountClass x V.blocks i.1 i.2 out)).mul (hcell i.1 out)
  have hAU (i : ℕ × Option ℕ) (out : Bool) :
      FieldAction out (fieldFamilies x) (fieldFamilies x) (U i) :=
    ((fieldFittedProjection d V A out).mul (fieldUpperCountClass x V.blocks i.1 i.2 out)).mul
      (fieldFamilies_energy x (cellEvent_measurable c M i.1) out)
  obtain ⟨α, hα, hPolar⟩ := exists_fieldPolarThreshold x T U hT hU hAT hAU
  have hα' : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1/3).trans hα.1, hα.2.trans (by norm_num)⟩
  obtain ⟨F, hRegion, hFlat, hMatch, hBound⟩ := hany α hα'
  refine ⟨α, hα, F, hRegion, hFlat, hMatch, hBound, fun j m => ?_⟩
  dsimp only
  rw [hRegion, hFlat]
  exact ⟨hT (j, m), hU (j, m), fun out => (hPolar (j, m) out).2⟩

end QG.Scalar.Scattering
