import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneProfile
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetColumn

/-! Projected columns of the inverse logarithmic normalization at
a conformal slice. The two signs range over the same Cartesian frame. -/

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

open scoped Matrix

local notation "FreePlane" => Matrix (Index) Component ℂ
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ

def flightFrameProjector (k : Space3) : Mat :=
  Matrix.of fun i j => screenCoordinate j k i

def flightFramePolarWeight (ψ : ℝ) (s b : Bool) (i : Component) : ℂ :=
  let q : ℂ := flightFrameQScale ψ i
  (2:ℂ)⁻¹ * (q + (if s = b then 1 else (-1:ℂ)) * q⁻¹)

def flightFramePolar (ψ : ℝ) (k : Space3) (s b : Bool) : Mat :=
  Matrix.of fun i j => flightFramePolarWeight ψ s b i * screenCoordinate j k i

def flightFrameModes (ψ : ℝ) (k : Space3) (b : Bool) : FreePlane :=
  ∑ s : Bool, flightFrameFreePlane s k * flightFramePolar ψ k s b

end QG.Scalar.Fields
