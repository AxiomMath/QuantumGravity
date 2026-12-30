import QG.Scalar.Fields.Flight.Columns.FlightFrameSchur

/-! Exact elimination on one physical input and its conjugate.
All three output columns use the same auxiliary vector. -/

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

local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ

local notation "AuxMatrix" => Matrix AuxiliarySlot AuxiliarySlot (Op)
local notation "AuxValues" => Matrix AuxiliarySlot AuxiliarySlot ℂ

variable {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

local notation "JetOp" => Matrix (Index) (Index) (Op)
local notation "Data" => (Index) → FourierLp

theorem flight_frame_act_neg [Fintype κ] (A : Matrix ι κ (Op)) (u : κ → FourierLp) :
    flightFrameAct A (-u) = -flightFrameAct A u := by
  funext i
  simp only [flightFrameAct,Pi.neg_apply,map_neg,Finset.sum_neg_distrib]

theorem flight_frame_schur_action (A : JetOp) (D : AuxOp) (S : AuxMatrix) (G R : FreeOp)
    (v w : Slots) :
    let U := flightFrameAct G v + flightFrameAct R w
    let q := flightFrameAct Dᴴ (flightFrameAct A U)
    let L := Dᴴ * (A * D)
    let a := -flightFrameAct S q
    let Y := flightFrameAct A (U + flightFrameAct D a)
    flightFrameAct Dᴴ Y = flightFrameAct (1 - L*S) q ∧
    ∀ F : FreeOp, flightFrameAct Fᴴ Y =
      flightFrameAct (flightFrameSchur A D S F G) v +
        flightFrameAct (flightFrameSchur A D S F R) w := by
  intro U q L a Y
  have hAdd {α β : Type} [Fintype β] (B : Matrix α β (Op)) (x y : β → FourierLp) :
      flightFrameAct B (x+y) = flightFrameAct B x + flightFrameAct B y :=
    (flight_frame_act_linear _ x y 1).1
  constructor
  · rw [flight_frame_act_sub,flight_frame_act_one,sub_eq_add_neg]
    simp only [Y,a,flight_frame_act_mul,L,hAdd,flight_frame_act_neg,q]
  intro F
  simp only [Y,a,q,U,flightFrameSchur,flight_frame_act_sub,flight_frame_act_mul,
    hAdd,flight_frame_act_neg]
  abel

end QG.Scalar.Fields
