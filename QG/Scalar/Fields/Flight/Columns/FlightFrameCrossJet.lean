import QG.Scalar.Fields.Flight.Columns.FlightFrameJetMatrix

/-! The unscaled rate against configuration part of the Hessian. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry.Hamiltonian Boson.TensorTests

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp

def flightFrameCrossJet (c : Constants) (z : Space3 → Jet) :
    Matrix (Index) (Index) (Op) :=
  Matrix.of fun r a => if flightFrameJetWeight r = 0 ∧ flightFrameJetWeight a = 1
    then flightFramePositionOp (fun x => (flightFrameJetEntry c z r a x : ℂ)) else 0

end QG.Scalar.Fields
