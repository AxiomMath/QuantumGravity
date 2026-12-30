import QG.Canonical.AppliedStress

/-! Width and frame held fixed in the centre estimates. -/

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel

/-- The comparison-frame margin on a spatial block in a physical history. -/
structure SplitFrame where
  ρ : ℝ
  positive : 0 < ρ
  h : Mat3
  posDef : h.PosDef
  margin : ∀ k l, |h k l - (1 : Mat3) k l| ≤ 3/16

end QG.Scalar.Measurements.Laboratory
