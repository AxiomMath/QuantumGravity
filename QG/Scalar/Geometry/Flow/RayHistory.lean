import QG.Scalar.Geometry.Flow.HistoryRay
import QG.Scalar.Geometry.Flow.Composition

/-! The signed-wait differential on controlled rays. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry
open ScalarModel

/-- The tangent of a qualified signed wait transports every controlled ray
through the actual flow, with a common bound on the tangent and its inverse. -/
def WaitDerivative (c : Constants) (flow : Amp → ℝ → Amp) (d τ K : ℝ) : Prop :=
  ∀ {δ : ℝ} {y : Amp} {t : ℝ}, δ ∈ Ioc 0 d → SmoothEnergy y → xNorm 6 y ≤ δ →
    |t| ≤ τ / δ → ∃ S : ScalarModel.Tangent, TangentBound K S ∧
    ∀ (x : ℝ → Amp) (w : Amp), x 0 = y → RayDerivative c x w →
      ∃ v : Amp, RayDerivative c (fun h => flow (x h) t) v ∧
        S.direct (toAmp c w) =ᵐ[volume] toAmp c v

end QG.Scalar.Geometry
