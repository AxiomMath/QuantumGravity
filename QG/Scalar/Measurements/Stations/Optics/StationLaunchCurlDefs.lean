import QG.Scalar.Measurements.NullFaces.Flux.StationProbeCurl

/-! The unnormalized odd mixed coefficient and its curl on a Bondi leaf. -/

noncomputable section

open MeasureTheory QG.ScalarModel
open QG.ScalarModel.Null (QuotientPoint oddCurl)
open QG.Canonical.Null (Diamond tangentMix)

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {b : ℝ}

def stationLaunchMix (D : Diamond e b z) (Y : Function3) (h : Metric4)
    (v a : QuotientPoint) : ℝ :=
  (∫ n : Angle, ∑ i, tangentMix D h a n.val v i * oddCurl Y n.val i ∂solid) / a.2^2

def stationLaunchCurl (D : Diamond e b z) (Y : Function3) (h : Metric4)
    (a : QuotientPoint) : ℝ :=
  let k := stationLaunchMix D Y h
  deriv (fun r => k (1,0) (a.1,r)) a.2 - deriv (fun u => k (0,1) (u,a.2)) a.1

end QG.Scalar.Measurements.Stations
