import QG.Scalar.Fields.Flight.Corrections.FlightFrameDouble
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogPair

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

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

local notation "Entries" => Component → Component → Op

def flightFrameAntiColumn (A B : Entries) (s : Bool) : JointOp :=
  let T := flightFrameTangentBlocks (-A) (-B)
  let L := NormedSpace.exp (flightFrameBlocks (flightFrameDouble T))
  flightFrameBlocks (fun i j => flightFrameBlock L (false,i) (s,j))

theorem flight_frame_anti_columns {V : In} {A B : Entries} {Y Z : FrameOp}
    (hY : ∀ v : Slots, Y (V v) = V (flightFrameBlocks A (fun j => flightFrameJ (v j))))
    (hZ : ∀ v : Slots, Z (V v) = V (flightFrameBlocks B (fun j => flightFrameJ (v j))))
    (u : Doubled) :
    let F := flightFrameAntiColumn A B
    NormedSpace.exp (flightFrameTangentOp (-Y) (-Z)) (flightFrameProjectPair V u) =
      flightFrameProjectPair V (F false u + F true (fun i => flightFrameJ (u i))) := by
  intro F
  let R := (flightFrameProjectPair V).restrictScalars ℝ
  let T := flightFrameTangentBlocks (-A) (-B)
  let L := NormedSpace.exp (flightFrameBlocks (flightFrameDouble T))
  have hNeg (D : Entries) (x : Slots) : flightFrameBlocks (-D) x = -flightFrameBlocks D x := by
    funext i
    simp only [flight_frame_blocks_apply, Pi.neg_apply, neg_apply, Finset.sum_neg_distrib]
  have hT (x : Doubled) : flightFrameTangentOp (-Y) (-Z) (R x) =
      R (flightFrameBlocks T (fun i => flightFrameJ (x i))) := by
    let a : Slots := fun j => x (false,j)
    let b : Slots := fun j => x (true,j)
    let v : Doubled := fun i => flightFrameJ (x i)
    have hBlocks := flight_frame_tangent_blocks (-A) (-B) v
    change (-Y (V a), -Z (V a) + -Y (V b)) =
      (V (fun i => flightFrameBlocks T v (false,i)), V (fun i => flightFrameBlocks T v (true,i)))
    have hFalse : (fun i => flightFrameBlocks T v (false,i)) =
        flightFrameBlocks (-A) (fun j => flightFrameJ (a j)) :=
      funext fun i => (hBlocks i).1
    have hTrue : (fun i => flightFrameBlocks T v (true,i)) =
        flightFrameBlocks (-B) (fun j => flightFrameJ (a j)) +
        flightFrameBlocks (-A) (fun j => flightFrameJ (b j)) :=
      funext fun i => (hBlocks i).2
    simp only [hFalse, hTrue, map_add, hNeg, map_neg, hY, hZ]
  have hColumn : (fun i => L (flightFrameDoubled u) (false,i)) =
      F false u + F true (fun i => flightFrameJ (u i)) := by
    funext i
    change L (flightFrameDoubled u) (false,i) =
      flightFrameBlocks (fun j k => flightFrameBlock L (false,j) (false,k)) u i +
      flightFrameBlocks (fun j k => flightFrameBlock L (false,j) (true,k))
        (fun k => flightFrameJ (u k)) i
    have hRow : L (flightFrameDoubled u) (false,i) =
        ∑ k, flightFrameBlock L (false,i) k (flightFrameDoubled u k) := by
      rw [← flight_frame_blocks_apply, flight_frame_blocks_eta]
    rw [hRow, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [flightFrameDoubled, Bool.false_eq_true, ite_true, ite_false, flight_frame_blocks_apply]
    exact add_comm _ _
  change NormedSpace.exp (flightFrameTangentOp (-Y) (-Z)) (R u) =
    R (F false u + F true (fun i => flightFrameJ (u i)))
  exact (flight_frame_double_exp (flightFrameTangentOp (-Y) (-Z)) R T hT u).trans
    (congrArg (fun x => R x) hColumn)

end QG.Scalar.Fields
