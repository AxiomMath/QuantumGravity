import QG.Scalar.Fields.Flight.Corrections.FlightFrameMoveDelta
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSplitPrincipal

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

def flightFramePlaneUnit (k : Space3) (s : Bool) : Mat := if s then 0 else Mask k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
    {P Z : E → Split} {B W : E → Space3 → Model} {n : ℕ}

theorem flight_frame_unit_split (hI : IsOpen I) (hn : 0 < n)
    (hP : FlightFrameSplit I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*n) • (P t - flightFrameUnit)) B 0)
    (hZ : FlightFrameSplit I (-(n:ℝ))
      (fun t l => (l:ℂ)^(2*n) • Z t) W 0) :
    FlightFrameSplit I 0 (fun t _ => P t) (fun _ _ => flightFramePlaneUnit) flightFramePlaneUnit ∧
    FlightFrameSplit I 0 (fun t _ => Z t) 0 0 := by
  have hUnit : FlightFrameSplit I 0 (fun _ _ => flightFrameUnit)
      (fun _ _ => flightFramePlaneUnit) flightFramePlaneUnit := by
    intro s
    cases s with
    | false => exact flight_frame_screen_matrix hI
    | true => exact FlightFrameMatrix.zero hI
  have unscale {A : E → Split} {F : E → Space3 → Model}
      (h : FlightFrameSplit I (-(n:ℝ)) (fun t l => (l:ℂ)^(2*n) • A t) F 0) :
      FlightFrameSplit I 0 (fun t _ => A t) 0 0 := by
    have hd := h.delay hn
    rw [neg_add_cancel] at hd
    refine hd.congr ?_ (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
    intro t _ l hl
    have hl₀ : (l:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hl).ne'
    simp only [smul_smul, ← mul_pow, inv_mul_cancel₀ hl₀, one_pow, one_smul]
  have hCorrection := unscale (A := fun t => P t - flightFrameUnit) hP
  refine ⟨(hCorrection.add hUnit hI).congr ?_ ?_ ?_, unscale hZ⟩
  · intro t _ _ _
    exact (sub_add_cancel (P t) flightFrameUnit).symm
  · intro t _ x k _
    exact (zero_add (flightFramePlaneUnit k)).symm
  · intro k _
    exact (zero_add (flightFramePlaneUnit k)).symm

end QG.Scalar.Fields
