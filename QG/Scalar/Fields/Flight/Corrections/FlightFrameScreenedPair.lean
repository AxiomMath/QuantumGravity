import QG.Scalar.Fields.Flight.Corrections.FlightFrameHighPair
import QG.Scalar.Fields.Flight.Columns.FlightFrameSlotProjection

/-! Cartesian entries of a quantized term and its transpose,
with the physical screen on input and output. -/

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

variable {ι : Type} [Fintype ι]

local notation "Mat" => Matrix Component Component ℂ

def flightFrameScreenedPair (m : ℕ) (i j : ι → Component) (p : ι → Function3)
    (a : ι → Space3 → ℂ) (b c : Component) : Op :=
  let S := fun u v => flightFrameMomentumOp (fun k => screenCoordinate v k u)
  let P := fun r => flightFramePositionOp (fun x => (p r x : ℂ))
  let M := fun r => flightFrameMomentumOp (flightFrameAngularHigh (a r) m)
  let N := fun r => flightFrameMomentumOp (fun k => conj (flightFrameAngularHigh (a r) m k))
  (2:ℂ)⁻¹ • ∑ r,
    (S b (i r) ∘L (P r ∘L flightFrameFlip (M r)) ∘L S (j r) c +
      S b (j r) ∘L (N r ∘L P r) ∘L S (i r) c)

def flightFrameScreenedSymbol (m : ℕ) (i j : ι → Component) (p : ι → ℂ)
    (a : ι → Space3 → ℂ) (k : Space3) (b c : Component) : ℂ :=
  let S := fun u v => screenCoordinate v k u
  let H := fun r => flightFrameAngularSymbol (a r) m
  (2:ℂ)⁻¹ * ∑ r,
    (S b (i r) * (p r * conj (H r (-k))) * S (j r) c +
      S b (j r) * (conj (H r k) * p r) * S (i r) c)

end QG.Scalar.Fields
