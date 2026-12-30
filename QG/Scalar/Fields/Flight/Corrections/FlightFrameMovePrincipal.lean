import QG.Scalar.Fields.Flight.Corrections.FlightFrameSplitPrincipal

/-! The order-one part of the generator after an exact step.
The derivative of the change has a vanishing flat part and
enters one order lower. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat
local notation "S" => flightFrameScreenOp

open Boson.TensorTests

local notation "run" => flightFrameRealAct
local notation "mix" => flightFrameRealMul

local notation "Mask" => flightFrameProjector
local notation "Model" => Space3 → Plane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
variable {d e : ℝ} {A B R : E → ℝ → Split} {F G : E → Space3 → Model}
  {a b : Model}

def flightFramePlaneMove (P R : Model) : Model :=
  flightFramePlaneMul (flightFramePlaneTurn P) (flightFramePlaneMul R P)

theorem FlightFrameSplit.move {P Z : E → Split} {V : E → Space3 → Model}
    (hR : FlightFrameSplit I 1 R F a)
    (hP : FlightFrameSplit I 0 (fun t _ => P t) G b)
    (hZ : FlightFrameSplit I 0 (fun t _ => Z t) V 0) (hI : IsOpen I) :
    FlightFrameSplit I 1 (fun t l => flightFrameMove (P t) (Z t) (R t l) l)
      (fun t x => flightFramePlaneMove (G t x) (F t x)) (flightFramePlaneMove b a) := by
  have h := hR.mul hP hI
  rw [add_zero] at h
  have he := (hP.turn hI).mul (h.velocity (by rw [sub_self]; exact hZ) hI) hI
  rw [zero_add] at he
  exact he

theorem FlightFrameSplit.operator (h : FlightFrameSplit I d A F a) (s : Bool) :
    ∃ G b, FlightFrameMatrix I d (fun t l => A t l s) G b :=
  ⟨_,_,h s⟩

end QG.Scalar.Fields
