import QG.Scalar.Integration.SlowRows.RegisteredSlowMixedShift
import QG.Scalar.Scattering.RadialRegistration

/-! Exact occupation shifts and zero-count blocks of the physical mixed row. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Fields.OccupiedSandwich Recognition
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private theorem slow_mixed_empty (N : Spectrum completedHilbert) : N.P ∅ = 0 :=
  ContinuousLinearMap.ext fun v => (lawZero N MeasurableSet.empty v).mp measure_empty

variable (c : Constants) (cut : ShearCut) (j m : ℕ) (a : Spins 3)
    {ann : Set Space3} (ha : MeasurableSet ann)
    (hAnn : ∀ q : Space3 × Space3, cubicLabMixed c cut j (cubicMixedPlane q) a ≠ 0 →
      q.1 ∈ ann ∧ q.2 ∈ ann ∧ q.1 + q.2 ∈ ann)

include hAnn

/-- The physical mixed block raises the annular occupation by one. -/
theorem slow_mixed_count_shift (d : ℝ) :
    let N := (relativeEntry_countBandNumber ann ha).spectral completedSectors
    let T : Op completedHilbert := cubicMixedSpinBlock (base c).F c cut j m a
    N.P {d + 1} * T = T * N.P {d} := by
  exact slow_mixed_count_intertwine completedSectors c.hbar c cut j m a ha hAnn
    (A := {d + 1}) (B := {d}) (measurableSet_singleton _) (measurableSet_singleton _) (fun t _ => by
      simp only [mem_singleton_iff]
      constructor <;> intro he <;> linarith)

/-- The mixed annihilation needs an occupied annular input leg. -/
theorem slow_mixed_count_zero_input :
    let N := (relativeEntry_countBandNumber ann ha).spectral completedSectors
    let T : Op completedHilbert := cubicMixedSpinBlock (base c).F c cut j m a
    T * N.P {0} = 0 := by
  intro N T
  have he : N.P ∅ * T = T * N.P {0} :=
    slow_mixed_count_intertwine completedSectors c.hbar c cut j m a ha hAnn
      (A := ∅) (B := {0}) MeasurableSet.empty (measurableSet_singleton _) (fun t ht => by
        simp only [Set.notMem_empty, mem_singleton_iff, false_iff]
        linarith)
  simpa only [slow_mixed_empty, zero_mul] using he.symm

/-- A nonzero mixed output already contains both active annular daughters. -/
theorem slow_mixed_count_zero_output :
    let N := (relativeEntry_countBandNumber ann ha).spectral completedSectors
    let T : Op completedHilbert := cubicMixedSpinBlock (base c).F c cut j m a
    N.P {0} * T = 0 := by
  intro N T
  have he : N.P {0} * T = T * N.P ∅ :=
    slow_mixed_count_intertwine completedSectors c.hbar c cut j m a ha hAnn
      (A := {0}) (B := ∅) (measurableSet_singleton _) MeasurableSet.empty (fun t ht => by
        simp only [Set.notMem_empty, mem_singleton_iff, iff_false]
        linarith)
  simpa only [slow_mixed_empty, mul_zero] using he

end QG.Scalar.Integration.RegisteredSplitting
