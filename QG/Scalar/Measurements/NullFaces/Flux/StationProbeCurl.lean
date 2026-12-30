import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterOddField
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMove

/-! The odd curl directly in the original metric variation on any Bondi leaf. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (Harmonics ModeIndex QuotientPoint angular oddCurl)
open QG.Canonical.Null (Diamond tangentMix)

namespace QG.Scalar.Laboratory

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

def stationProbeMixed (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (h : Metric4)
    (v a : QuotientPoint) : ℝ :=
  (∫ n : Angle, ∑ i, tangentMix D h a n.val v i * oddCurl (H.atMode j) n.val i ∂solid) /
    (a.2^2 * angular j)

/-- Antisymmetrization removes the second derivatives of the tensor
potential in the canonical odd profile. -/
def stationProbeCurl (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (h : Metric4)
    (a : QuotientPoint) : ℝ :=
  let k := stationProbeMixed D H j h
  a.2^3 * Real.sqrt (angular j/(angular j-2)) / Real.sqrt (c.gamma*c.hbar) *
    (deriv (fun r => k (1,0) (a.1,r)) a.2 - deriv (fun u => k (0,1) (u,a.2)) a.1) / D.k a

end QG.Scalar.Laboratory
