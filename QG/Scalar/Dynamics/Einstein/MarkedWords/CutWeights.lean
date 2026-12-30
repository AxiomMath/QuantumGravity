import QG.Scalar.Fields.Returns.Closing.RareReturnWickPairDilation
import QG.Scalar.Fields.Reconstruction.ProbeRemovalWeight

/-! Infrared weights for the pulled-back quadratic. One quarter
power prices the two retained legs, and the second quarter absorbs
the logarithmic shell ratios in the contracted leg. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields

def shellStretch (r L : ℝ) := 2 * rareReturn_annularLog r L

def legLoss (r : ℝ) := max 1 (r ^ (-1/4 : ℝ))

def probePlaneEnvelope (k : Space3) : ℝ := ‖k‖ ^ (-5/4 : ℝ) / (1+‖k‖)

end QG.Scalar.Dynamics.Einstein
