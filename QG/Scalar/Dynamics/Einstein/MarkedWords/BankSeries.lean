import QG.Scalar.Integration.Experiments.RegisteredMarkedColumns
import QG.Scalar.Integration.Placement.RegisteredFixedCopy

/-! The depth-zero estimate used by both outputs of the marked
inverse. The unused reserve and the admitted projection are summed
at the very same dyad. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Witness
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)

set_option autoImplicit false

def ResponseBankSeries {c : Constants} {S : PhysicalSources (elementaryInputs c).witness}
    (E : FactorInputs S) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ (v : ℕ → completedHilbert.E) (R : ℝ), 0 ≤ R →
    (∀ j, E.source.level 0 (j, true) (v j) + E.source.level 0 (j, false) (v j) = v j) →
    (∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ (23/15 : ℝ) * ‖v j‖)^2 ≤ R^2) →
    ∃ V, HasSum v V ∧ QG.Scalar.Integration.RegisteredHead.Mixed c V (C * R)

end QG.Scalar.Fields
