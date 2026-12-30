import QG.Scalar.Integration.Operations.RegisteredCommonClock
import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshPlateau

/-! See Volume I (10.4), `sp:I:eq:mesh-gradient`, and `sp:IV:stress:eq:mesh`. The regular
mesh index precedes the slower clock plateaux. The two constructions use the same band,
floor and dyadic window throughout. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace QG.Scalar.Integration

open ScalarModel
open ScalarModel.BH Filter
open Fields (physicalTrace_mesh_plateau_accuracy physicalTrace_mesh_plateau_active_accuracy)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : Canonical.BH.Pair J} {A : ScheduleInputs}
    {extra : StageSchedule A → ScheduleInputs} (D : RegisteredClockStarts a A extra)

namespace RegisteredClockStarts

/-- The bandwidth and shear index in the earlier regular mesh. -/
def regular (N : ℕ) : Schedule :=
  D.early.registeredDyadicClock D.q D.bandwidthStart D.bandwidthGap N registeredClockGrowth
    D.early.regularBand registeredClockGrowth_slow D.early.regularBand_slow
    D.early.regularBand_aperture

theorem regular_fields (N : ℕ) :
    (D.regular N).floor = (D.schedule N).floor ∧
    (D.regular N).band = (D.schedule N).band ∧
    (D.regular N).m = D.early.dyadicDepth ∧
    ∀ᶠ j in atTop, (D.regular N).band j = (2:ℝ) ^ (j / (D.regular N).m j) :=
  ⟨(D.timing N).1.symm, rfl, rfl, D.early.regularBand_eventually⟩

/-- Rapid conversion on the final band, even across a jump of the
earlier plateaux. The accuracy exponent uses the mesh index. -/
theorem regular_accuracy (N n : ℕ) :
    let b := (D.schedule N).band
    let m := D.early.dyadicDepth
    (∀ᶠ j in atTop, (b j ^ (m j ^ 2))⁻¹ ≤ (r j ^ n)⁻¹) ∧
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j →
      (b j ^ (m j ^ 2))⁻¹ ≤ (4:ℝ)^n * (R ^ n)⁻¹ := by
  have h := (D.regular_fields N).2.2.2
  exact ⟨physicalTrace_mesh_plateau_accuracy (D.regular N) h n,
    physicalTrace_mesh_plateau_active_accuracy (D.regular N) h n⟩

end RegisteredClockStarts

end QG.Scalar.Integration
