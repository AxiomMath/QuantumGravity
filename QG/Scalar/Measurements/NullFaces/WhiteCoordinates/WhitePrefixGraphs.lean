import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WhiteGraph

/-! The multiplier graph norm and the uniform finite-prefix condition. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson

/-- The graph norm of the real one-body multiplier. -/
def whiteGraphSize (w : Space3 → ℝ) (u : whiteWeightedDomain w) : ℝ :=
  ‖u.val‖ + ‖whiteWeightedMap w u‖

/-- A single graph constant controls all finite prefixes of the same basis. -/
def WhitePrefixGraphBound (w : Space3 → ℝ) (b : WhiteBasis) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (u : whiteWeightedDomain w), ∃ hp : project b n u.val ∈ whiteWeightedDomain w,
    whiteGraphSize w ⟨project b n u.val, hp⟩ ≤ C * whiteGraphSize w u

end QG.Scalar.Laboratory
