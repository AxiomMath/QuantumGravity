import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-! Finite real planes used for the simultaneous two-copy approximation. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Every finite list of noncentral labels can be exchanged on two
orthogonal sides, with dimension times squared complex defect small. -/
def StationPlaneApproximation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : ClosedSubmodule ℝ E) (D : Submodule ℝ E) : Prop :=
  ∀ s : Finset E, (∀ u ∈ s, u ∈ D) → ∀ δ > (0 : ℝ),
    ∃ L G : Submodule ℝ E, Module.Finite ℝ L ∧ Module.Finite ℝ G ∧
      L ≤ K.toSubmodule ∧ G ≤ K.symplComp.toSubmodule ∧
      (∀ u ∈ s, u ∈ L ⊔ G) ∧
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 / 2 ∧
        (∀ x ∈ L ⊔ G, ∃ y ∈ L ⊔ G, ‖Complex.I • x - y‖ ≤ d * ‖x‖) ∧
        1152 * (Module.finrank ℝ ↥(L ⊔ G) : ℝ) * d ^ 2 ≤ δ ^ 2

end QG.Scalar.Measurements.Stations
