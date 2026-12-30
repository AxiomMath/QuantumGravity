import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Canonical.BlackHoles.HighClock

/-! The selected high clock on the smaller classical chart. -/

noncomputable section

namespace QG.Scalar.Integration.ChartRestriction

open ScalarModel

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

/-- Reindex the original high clock and compression at the restricted
realization, retaining all their physical operators. -/
def clock {c : Constants} {s : ℝ}
    (x : Realized c) (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)
    {f : Factors x} {J : ℝ} (d : Canonical.BH.HighClock x f J) :
    Canonical.BH.HighClock (cut x hs hr) (maps x hs hr f) J :=
  { d with
    data := { d.data with
      guard := { d.data.guard with }
      windows := { d.data.windows with } } }

end QG.Scalar.Integration.ChartRestriction
