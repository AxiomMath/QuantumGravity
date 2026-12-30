import QG.Canonical.UpperClock
import QG.Canonical.LowerClock
import QG.Canonical.RadialPulse

/-! Volumes II and V · The prescribed upper insertion, frame exchange, lower insertion and
shift, cell fit, and cancelling pulses determine the common radial factor. -/

noncomputable section

namespace QG.Canonical.RadialProduct
open ScalarModel RadialGroup

variable {c : Constants} {x : Realized c}

structure Data (p : Packets x) (A : CollisionData) (f : Factors x) where
  M : RadialDelay.UpperMesh
  ϑ : LogMass.Cutoff
  massUnit : ϑ.massUnit = c.mass
  V : CellReserve.Data x M ϑ
  d : RadialDelay.Design c M
  windowsAboveThreshold : M.B < d.windows.high
  bands : ActiveBands.Data
  low : LowerClock.Data p A ϑ bands (c.mass * M.B)
  pulse : RadialPulse.Pulse A p ϑ d
  upper : UpperClock.Data d V
  lowOutside : ∀ v, let u := x.F.energy.P (Set.Ioo 0 (c.mass * M.B))ᶜ v
    low.shift.run 1 u = u ∧ low.insert.run 1 u = u
  pulseBelow : ∀ v, let u := x.F.energy.P (Set.Iio (c.mass * M.B)) v
    pulse.apply u = u
  pulseEnds : trivialEnds x pulse.apply
  shiftEnds : trivialEnds x (low.shift.run 1)
  swapEnds : trivialEnds x upper.frame.swap
  product : ∀ v,
    f.radial v = upper.insert.run 1 (upper.frame.swap (low.apply (upper.fit.map (pulse.apply v))))

theorem Data.sharedTotal {p : Packets x} {A : CollisionData} {f : Factors x} (R : Data p A f) :
    R.pulse.total.op = R.upper.total.op :=
  R.pulse.total.op_unique R.upper.total

end QG.Canonical.RadialProduct
