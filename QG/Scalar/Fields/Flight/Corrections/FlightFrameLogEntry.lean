import QG.Scalar.Fields.Flight.Corrections.FlightFrameLeading
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection

/-! For diagonal multiplication D and the physical projection Π,
the extension D + DΠ − ΠD reduces after projection to ΠDΠ. Its
order-zero symbol on the full Cartesian space is just D. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

def flightFrameLogEntry (p : Function3) (i j : Component) : Op :=
  let D := fun a => flightFramePositionOp (fun x => ((flightFrameScale a * p x : ℝ) : ℂ))
  let P := flightFrameMomentumOp (fun k => screenCoordinate j k i)
  (if i = j then D i else 0) + D i ∘L P - P ∘L D j

end QG.Scalar.Fields
