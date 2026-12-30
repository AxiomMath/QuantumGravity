import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Laboratory.Newton.Densities.NewtonWindowJets

/-! The physical window jets for both installed lower-edge tapers. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private positionBump_compactSupport edgeTaper_measurable edgePrimeTaper_measurable
  edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialStageTheta_prime_support from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The two translated derivatives use the original lower-edge tapers on
all order-two inputs, at every positive physical window scale. -/
theorem newton_edge_window_jets (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) {y : Amp} (hy : X 2 y) :
    Nonempty (TrialEinsteinWindowPositionJets (newtonEdgeOperators c F j hj hq ℓ hℓ) hy) := by
  apply newton_window_position_jets (newtonEdgeOperators c F j hj hq ℓ hℓ)
    hℓ (trialPositionBump_contDiff 3) positionBump_compactSupport
    (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k))
    (edgeTaper_zero c F j hj hq) (edgePrimeTaper_measurable c j)
    (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)) _ hy
  intro k hk
  by_contra hn
  exact hk (trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq) hn)

end QG.Scalar.Laboratory
