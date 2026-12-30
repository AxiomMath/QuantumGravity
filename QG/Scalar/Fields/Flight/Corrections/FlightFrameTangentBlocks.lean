import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks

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


variable {ι : Type*} [Fintype ι]
local notation "Vec" => ι → FourierLp
local notation "Blocks" => ι → ι → Op

/-- Complex Cartesian entries acting on the value and its variation. -/
def flightFrameTangentBlocks (A B : Blocks) (i j : Bool × ι) : Op :=
  if i.1 = j.1 then A i.2 j.2 else if i.1 then B i.2 j.2 else 0

theorem flight_frame_tangent_blocks (A B : Blocks) (u : Bool × ι → FourierLp) (i : ι) :
    let v := fun j => u (false,j)
    let w := fun j => u (true,j)
    let T := flightFrameBlocks (flightFrameTangentBlocks A B)
    T u (false,i) = flightFrameBlocks A v i ∧
    T u (true,i) = flightFrameBlocks B v i + flightFrameBlocks A w i := by
  simp only [flight_frame_blocks_apply,Fintype.sum_prod_type,Fintype.sum_bool,
    flightFrameTangentBlocks,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
    zero_apply,Finset.sum_const_zero,zero_add]
  exact ⟨trivial,add_comm ..⟩

end QG.Scalar.Fields
