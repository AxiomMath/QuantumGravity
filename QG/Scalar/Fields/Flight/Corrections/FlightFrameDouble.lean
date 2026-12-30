import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpIntertwine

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

def flightFrameDouble (A : Blocks) (i j : Bool × ι) : Op :=
  if i.1 = j.1 then 0 else
    if i.1 then flightFrameFlip (A i.2 j.2) else A i.2 j.2

def flightFrameDoubled (u : Vec) (i : Bool × ι) : FourierLp :=
  if i.1 then flightFrameJ (u i.2) else u i.2
open private frame_exp_intertwines from QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExp in
theorem flight_frame_double_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (Y : F →L[ℝ] F) (V : (Vec) →L[ℝ] F) (A : Blocks)
    (hY : ∀ u : Vec, Y (V u) = V (flightFrameBlocks A (fun i => flightFrameJ (u i))))
    (u : Vec) :
    NormedSpace.exp Y (V u) = V (fun i =>
      NormedSpace.exp (flightFrameBlocks (flightFrameDouble A)) (flightFrameDoubled u) (false,i)) := by
  let J : (Vec) →L[ℝ] Vec := ContinuousLinearMap.pi fun i =>
    flightFrameJ.comp (ContinuousLinearMap.proj i)
  let X := ((flightFrameBlocks A).restrictScalars ℝ).comp J
  let L : (Vec) →L[ℝ] (Bool × ι → FourierLp) := ContinuousLinearMap.pi fun i =>
    if i.1 then flightFrameJ.comp (ContinuousLinearMap.proj i.2) else ContinuousLinearMap.proj i.2
  let T := flightFrameBlocks (flightFrameDouble A)
  have hL (x : Vec) : L x = flightFrameDoubled x := by
    funext i
    rcases i with ⟨b, i⟩
    cases b <;> rfl
  have hX (x : Vec) : X x = flightFrameBlocks A (fun i => flightFrameJ (x i)) := rfl
  have hSquare (x : Vec) : L (X x) = (T.restrictScalars ℝ) (L x) := by
    rw [hL (X x), hL x, hX]
    change flightFrameDoubled (flightFrameBlocks A (fun i => flightFrameJ (x i))) =
      flightFrameBlocks (flightFrameDouble A) (flightFrameDoubled x)
    funext i
    rcases i with ⟨b, i⟩
    cases b <;> simp only [flightFrameDoubled, flight_frame_blocks_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, flightFrameDouble,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, zero_apply,
      Finset.sum_const_zero, zero_add, add_zero, flight_frame_flip_apply, map_sum]
  have hIntertwine := frame_exp_intertwines V X Y (fun x => by rw [hX]; exact (hY x).symm) u
  have hDouble := frame_exp_intertwines L X (T.restrictScalars ℝ) hSquare u
  have hComplex : NormedSpace.exp (T.restrictScalars ℝ) (flightFrameDoubled u) =
      NormedSpace.exp T (flightFrameDoubled u) :=
    flight_frame_exp_real T (flightFrameDoubled u)
  rw [hL (NormedSpace.exp X u), hL u, hComplex] at hDouble
  have hProject : (fun i => NormedSpace.exp T (flightFrameDoubled u) (false, i)) =
      NormedSpace.exp X u := by
    funext i
    exact (congrFun hDouble (false, i)).symm
  calc
    NormedSpace.exp Y (V u) = V (NormedSpace.exp X u) := hIntertwine.symm
    _ = _ := congrArg (fun x => V x) hProject.symm

end QG.Scalar.Fields
