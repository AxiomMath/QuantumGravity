import QG.Scalar.Fields.Flight.Ward.FlightFrameWardRows
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterLocalGaugeMomentum

/-! The cut formula on an arbitrary metric and scalar variation.
Only the shift, the trace and the radial mixed row are differentiated.
The monopole uses the second component of the same momentum. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open QG.Canonical.Null (tangentMix tangentBlock)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private seedHighPolarB seedHighPolarM from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

/-- The two constraint momenta in terms of the six values at one sphere. -/
def flightFrameWardMomentum (P : SeedDiamondRawInputs e z τ b)
    (a : ℝ) (p : QuotientPoint) (X : Duo) (U Ur ℓ w : ℝ) : Duo :=
  let r := p.2
  let V := P.fields.V p
  let q := 2 * monopoleG P p - V * radialSliceDeriv P.fields.φ p
  ![a / c.gamma * (r^4 * Ur / P.fields.k p + r^2 * ℓ) + polarA c a * r * X 0,
    q * X 1 - (2 / c.gamma) * (w + a*r^2*U - V*ℓ)]

/-- Local shape and momentum after fixing zero angular and time
gauge coordinates at the radius of the observation. -/
def flightFrameWardLocal (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (h : Source) (p : QuotientPoint) : Duo × Duo :=
  let D := P.realize hχ hz
  let a := angular j
  let r := p.2
  let F := SeedMasterAmplitude.project D H j h
  let A := flightFrameWardRadial D H j h.1 p
  let B := flightFrameWardMixed D H j h.1
  let T := flightFrameWardTrace D H j h.1
  let k := P.fields.k
  let d := fun q : QuotientPoint => P.fields.V q / q.2
  let m := fun q : QuotientPoint => k q / q.2^2
  let t := fderiv ℝ T p (0,1) + a*r*B p/2
  let ψ := F.scalar p - radialSliceDeriv P.fields.φ p * T p
  let X : Duo := ![polarA c a * (r * F.shear p), r * ψ]
  let U := F.shift p - m p * T p
  let Ur := radialSliceDeriv F.shift p - (-fderiv ℝ B p (1,0) +
    fderiv ℝ m p (0,1) * T p + m p * (d p * A + t))
  let ℓ := F.lapse p - (t + fderiv ℝ k p (0,1) * T p / k p + d p * A)
  let w := F.clock p - r * (fderiv ℝ d p (0,1) * T p +
    2 * fderiv ℝ T p (1,0) - d p * t - (d p)^2 * A)
  (X,flightFrameWardMomentum P a p X U Ur ℓ w)

def flightFrameWardEven (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (h : Source) (p : QuotientPoint) : ℝ :=
  let Y := flightFrameWardLocal P hχ hz H j h p
  if j.degree = 0 then
    let g := monopoleG P p
    (Y.1 1 - g*(Y.2 1 / g^2)) / Real.sqrt c.hbar
  else
    let q := (seedHighPolarM P (angular j) p)⁻¹ *ᵥ Y.2
    let Z := Y.1 - seedHighPolarB P (angular j) p *ᵥ q
    Z (if j.type = .polar then 0 else 1) / Real.sqrt c.hbar

end QG.Scalar.Fields
