import QG.Registration.Span
import QG.Registration.Complement

noncomputable section
open Finsupp TopologicalSpace

namespace QG.Registration

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One unitary carries every column to its prescribed image, including zero columns. -/
theorem exactRegistration : QG.Targets.ExactRegistration F H := by
  intro _ _ _ _ hF hH n v w h
  obtain ⟨J, hJ⟩ := extendSubspaces hF hH (spanEquiv h)
  refine ⟨J, fun i => ?_⟩
  have hi := hJ ((linearCombination ℂ v).rangeRestrict (single i 1))
  rw [spanEquiv_apply] at hi
  change J (linearCombination ℂ v (single i 1)) = linearCombination ℂ w (single i 1) at hi
  simpa only [linearCombination_single, one_smul] using hi

end QG.Registration
