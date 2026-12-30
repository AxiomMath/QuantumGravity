import QG.Scalar.Integration.Charts.ChartRestriction
import QG.Canonical.RadialProduct

/-! Retain the chosen radial data when shrinking the registered classical chart. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Witness Canonical

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {s : ℝ}
    (hs : 0 < s) (hr : s ≤ x.Q.cutoff.chart.radius)

local notation "Y" => QG.Scalar.Integration.ChartRestriction.cut x hs hr

/-- Keep the packet injections and collision measures on the original carrier. -/
def newtonRestrictedPackets (p : Packets x) : Packets Y :=
  { p with }

private def restrictedFlow (G : RadialGroup.Flow x) : RadialGroup.Flow Y :=
  { G with }

private def restrictedCarrier {ϑ : LogMass.Cutoff} {w : ℕ → Option ℝ}
    (T : LogMass.Carrier x ϑ w) : LogMass.Carrier Y ϑ w :=
  { T with }

private def restrictedReserve {M : RadialDelay.UpperMesh} {ϑ : LogMass.Cutoff}
    (V : CellReserve.Data x M ϑ) : CellReserve.Data Y M ϑ :=
  { V with
    four := fun j hj =>
      let A := V.four j hj
      { A with lane := { A.lane with } }
    large := fun j k hj hk =>
      let A := V.large j k hj hk
      { A with lane := { A.lane with } } }

private def restrictedFrame {M : RadialDelay.UpperMesh} {X : Op x.H}
    (F : CellFrame.Data x M X) : CellFrame.Data Y M X :=
  { F with
    injection := { F.injection with }
    reference := { F.reference with } }

variable {p : Packets x} {A : CollisionData} {ϑ : LogMass.Cutoff}
    {bands : ActiveBands.Data} {b : ℝ} {M : RadialDelay.UpperMesh}
    {d : RadialDelay.Design c M} {V : CellReserve.Data x M ϑ}

private def restrictedLow (L : LowerClock.Data p A ϑ bands b) :
    LowerClock.Data (newtonRestrictedPackets hs hr p) A ϑ bands b :=
  { L with
    total := restrictedCarrier hs hr L.total
    shift := restrictedFlow hs hr L.shift
    insert := restrictedFlow hs hr L.insert }

private def restrictedPulse (Z : RadialPulse.Pulse A p ϑ d) :
    RadialPulse.Pulse A (newtonRestrictedPackets hs hr p) ϑ d :=
  { Z with
    total := restrictedCarrier hs hr Z.total
    first := restrictedFlow hs hr Z.first
    second := restrictedFlow hs hr Z.second }

private def restrictedFit (F : UpperClock.Fit (x := x) d V) :
    UpperClock.Fit (x := Y) d (restrictedReserve hs hr V) :=
  { F with region := { F.region with } }

private def restrictedUpper (U : UpperClock.Data (x := x) d V) :
    UpperClock.Data (x := Y) d (restrictedReserve hs hr V) :=
  { U with
    fit := restrictedFit hs hr U.fit
    frame := restrictedFrame hs hr U.frame
    total := restrictedCarrier hs hr U.total
    insert := restrictedFlow hs hr U.insert }

/-- The restricted chart has the same radial factors, pulse, and flat resolution. -/
def newtonRestrictedRadial {f : Factors x} (R : RadialProduct.Data p A f) :
    RadialProduct.Data (newtonRestrictedPackets hs hr p) A
      (QG.Scalar.Integration.ChartRestriction.maps x hs hr f) :=
  { R with
    V := restrictedReserve hs hr R.V
    low := restrictedLow hs hr R.low
    pulse := restrictedPulse hs hr R.pulse
    upper := restrictedUpper hs hr R.upper }

end QG.Scalar.Laboratory
