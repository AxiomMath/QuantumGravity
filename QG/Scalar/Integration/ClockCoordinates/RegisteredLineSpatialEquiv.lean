import QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeView
import QG.Registration.Complement

/-! Identify the added summand with the part of the allowed spatial
subspace left over by the original read. -/

noncomputable section

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open private ageSpatial_countable from QG.Scalar.Integration.ClockCoordinates.RegisteredLineAgeView

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The annular complement and the positive projection are both
separable Hilbert spaces with countably infinite bases. -/
def lineSpatialEquiv {μ : Measure Front.Fine} [IsFiniteMeasure μ] {j : ℕ}
    {R : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))}
    {A : Op completedHilbert} (hA : IsStarProjection A) (hInf : ¬ FiniteDimensional ℂ A.range)
    (hSpare : ¬ FiniteDimensional ℂ ↥(spatialSpace μ j ⊓ R.rangeᗮ)) :
    A.range ≃ₗᵢ[ℂ] ↥(spatialSpace μ j ⊓ R.rangeᗮ) := by
  let _ := ageSpatial_countable
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let _ : SecondCountableTopology (Lp completedHilbert.E 2 (μ.prod (volume : Measure Space3))) :=
    Lp.SecondCountableTopology
  have hProj : IsIdempotentElem A := hA.isIdempotentElem
  let _ : CompleteSpace A.range :=
    (ContinuousLinearMap.IsIdempotentElem.isClosed_range hProj).completeSpace_coe
  let _ : CompleteSpace ↥(spatialSpace μ j ⊓ R.rangeᗮ) :=
    ((isClosed_spatialSpace μ j).inter (Submodule.isClosed_orthogonal R.range)).completeSpace_coe
  exact Registration.equivOfSeparableInfinite hInf hSpare

end QG.Scalar.Integration.RegisteredClockBlocks
