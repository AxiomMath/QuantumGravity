import QG.Scalar.Fields.Flight.Corrections.FlightFrameUnitSplit
import QG.Scalar.Fields.Flight.Corrections.FlightFrameMovePrincipal
import QG.Scalar.Fields.Flight.Corrections.FlightFramePlaneAnti

/-! The screened unit on either side of the diagonal leading
operator preserves its two principal symbols. -/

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

local notation "direct" => flightFramePlaneDirect
local notation "unitPlane" => flightFramePlaneUnit
local notation "mulPlane" => flightFramePlaneMul
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {R : E → ℝ → Split} {P Z : E → Split}
  {F : E → Space3 → Space3 → ℂ} {f : Space3 → ℂ}

private theorem direct_unit (a : Space3 → ℂ) {k : Space3} (hk : k ≠ 0) :
    mulPlane (direct a) unitPlane k = direct a k ∧
    mulPlane (flightFramePlaneTurn unitPlane) (direct a) k = direct a k := by
  have h := flight_frame_projector_square hk
  constructor <;> funext s <;> cases s <;>
    simp [flightFramePlaneMul,flightFramePlaneTurn,flightFramePlaneUnit,flightFramePlaneDirect,h]

theorem FlightFrameSplit.right_unit
    (hR : FlightFrameSplit I 1 R (fun t x => direct (F t x)) (direct f))
    (hP : FlightFrameSplit I 0 (fun t _ => P t) (fun _ _ => unitPlane) unitPlane)
    (hZ : FlightFrameSplit I 0 (fun t _ => Z t) 0 0) (hI : IsOpen I) :
    FlightFrameSplit I 1 (fun t l => mix (R t l) (P t) - ((l:ℂ)⁻¹)^2 • Z t)
      (fun t x => direct (F t x)) (direct f) := by
  have h := hR.mul hP hI
  rw [add_zero] at h
  refine (h.velocity (by rw [sub_self]; exact hZ) hI).congr (fun _ _ _ _ => rfl) ?_ ?_
  · exact fun t _ x k hk => (direct_unit (F t x) hk).1.symm
  exact fun k hk => (direct_unit f hk).1.symm

theorem FlightFrameSplit.keep_direct
    (hR : FlightFrameSplit I 1 R (fun t x => direct (F t x)) (direct f))
    (hP : FlightFrameSplit I 0 (fun t _ => P t) (fun _ _ => unitPlane) unitPlane)
    (hZ : FlightFrameSplit I 0 (fun t _ => Z t) 0 0) (hI : IsOpen I) :
    FlightFrameSplit I 1 (fun t l => flightFrameMove (P t) (Z t) (R t l) l)
      (fun t x => direct (F t x)) (direct f) := by
  have h := (hP.turn hI).mul (hR.right_unit hP hZ hI) hI
  rw [zero_add] at h
  exact h.congr (fun _ _ _ _ => rfl)
    (fun t _ x _ hk => (direct_unit (F t x) hk).2.symm)
    (fun _ hk => (direct_unit f hk).2.symm)

end QG.Scalar.Fields
