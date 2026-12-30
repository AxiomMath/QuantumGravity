import QG.Scalar.Measurements.Stations.Rays.StationRayBase
import QG.Scalar.Measurements.Stations.Rays.StationCutMode

/-! Factorization of the regular Cauchy data through a scalar line wave. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Lowered data for a single angular mode. Each intermediate pair is
regular at the axis and can have a nonzero rim value. -/
def StationRayLink (t d : ℝ) (h : ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  | 0, q, p => ∀ r > (0:ℝ), q r = stationRayQ d h r ∧ p r = stationRayP d h r
  | n+1, q, p => ∃ Q P : ℝ → ℝ, StationCutRegular t Q P ∧ StationRayLink t d h n Q P ∧
      ∀ r > (0:ℝ), -deriv Q r + ((n:ℝ)+1)*(Q r/r) = p r ∧
        P r = -deriv q r - ((n:ℝ)+1)*(q r/r)

end QG.Scalar.Measurements.Stations
