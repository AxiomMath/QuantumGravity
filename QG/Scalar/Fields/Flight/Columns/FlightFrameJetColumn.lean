import QG.Scalar.Fields.Flight.Corrections.FlightFramePrincipal
import QG.Scalar.Fields.Flight.Columns.FlightFrameJetFlat
import QG.Scalar.Fields.Flight.Columns.FlightFrameRestoreRead

/-! The value factor l⁻² sits in the Hessian. These columns
therefore have order 1 for the auxiliary and 1/2 for each sign
of the free amplitude, less one on the value rows. -/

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

local notation "Op" => FourierLp →L[ℂ] FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}

open scoped Matrix

variable {ι κ : Type*}

local notation "AuxOp" => Matrix (Index) AuxiliarySlot (Op)
local notation "AuxPlane" => Matrix (Index) AuxiliarySlot ℂ
local notation "FreeOp" => Matrix (Index) Component (Op)
local notation "FreePlane" => Matrix (Index) Component ℂ

def FlightFrameJetColumn (I : Set E) (d : ℝ) (D : ℝ → Matrix (Index) ι (Op))
    (F : Space3 → Matrix (Index) ι ℂ) : Prop :=
  ∀ i j,
    FlightFramePrincipal I (d - flightFrameJetWeight i) (fun _ l => D l i j)
      (fun _ _ k => F k i j) (fun k => F k i j) ∧
    FlightFramePrincipal I (d - flightFrameJetWeight i) (fun _ l => star (D l i j))
      (fun _ _ k => conj (F k i j)) (fun k => conj (F k i j))

def flightFrameAuxColumn (l : ℝ) : AuxOp :=
  Matrix.of fun i j => match i with
    | .inr (.inr a,none) => if a = j then 1 else 0
    | .inr (.inr a,some r) => if a = j then flightFrameBandD l r else 0
    | _ => 0

def flightFrameAuxPlane (k : Space3) : AuxPlane :=
  Matrix.of fun i j => match i with
    | .inr (.inr a,none) => if a = j then 1 else 0
    | .inr (.inr a,some r) => if a = j then (k r:ℂ) * Complex.I else 0
    | _ => 0

def flightFrameFreeColumn (s : Bool) (l : ℝ) : FreeOp :=
  Matrix.of fun i j => match i with
    | .inl a => if a = j then (if s then Complex.I else -Complex.I) • flightFrameP l else 0
    | .inr (.inl a,none) => if a = j then flightFrameQ l else 0
    | .inr (.inl a,some r) => if a = j then flightFrameBandD l r * flightFrameQ l else 0
    | _ => 0

def flightFrameFreePlane (s : Bool) (k : Space3) : FreePlane :=
  Matrix.of fun i j => match i with
    | .inl a => if a = j then (if s then Complex.I else -Complex.I) * (Real.sqrt ‖k‖ : ℂ) else 0
    | .inr (.inl a,none) => if a = j then (Real.sqrt ‖k‖ : ℂ)⁻¹ else 0
    | .inr (.inl a,some r) => if a = j then (k r:ℂ) * Complex.I * (Real.sqrt ‖k‖ : ℂ)⁻¹ else 0
    | _ => 0

end QG.Scalar.Fields
