import QG.Boson.TensorTests.Screen
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetFlat
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneMode

/-! Real directions underlying the purely imaginary momentum and
gradient entries of the normalized positive and negative modes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)

open Boson.TensorTests

local notation "Entries" => Component → ℝ
local notation "Rate" => (Index) → ℝ
local notation "Mat" => Matrix Component Component ℂ

def flightFrameTensor (v : Entries) : Mat3 :=
  Matrix.of fun i j => v (tt i j)

def flightFrameScreenRow (k : Space3) (i : Component) : Entries :=
  fun j => (screenCoordinate i k j).re

def flightFrameQScale (ψ : ℝ) : Component → ℝ
  | .inl _ => ψ^2
  | .inr _ => (ψ^2)⁻¹

def flightFramePolarity (s : Bool) : ℝ := if s then -1 else 1

def flightFramePlaneProfile (ψ : ℝ) (k : Space3) (s : Bool) (v : Entries) : Rate
  | .inl i => -flightFramePolarity s * ‖k‖ * (flightFrameQScale ψ i)⁻¹ * v i
  | .inr (.inl i,some r) => k r * flightFrameQScale ψ i * v i
  | _ => 0

def flightFrameAuxProfile (k : Space3) (v : AuxiliarySlot → ℝ) : Rate
  | .inr (.inr i,some r) => k r * v i
  | _ => 0

def flightFrameJetSum (c : Constants) (v : Rate) : Jet :=
  ∑ i, v i • flightFrameJetSlot c i

end QG.Scalar.Fields
