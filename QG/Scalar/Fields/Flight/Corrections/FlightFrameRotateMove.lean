import QG.Scalar.Fields.Flight.Corrections.FlightFrameRotateSlots
import QG.Scalar.Fields.Flight.Corrections.FlightFrameChange
import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask

/-! A rotated input intertwines the two rows of an exact
tangent change, so the velocity commutator itself transforms
by the inverse first row. -/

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


local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Rot" => Space3 ≃ₗᵢ[ℝ] Space3

attribute [local instance] flightFrameTopology frameTangentTopology

open QG.Scalar.Binding.PressureFillingGateCovariance
local notation "rot" => flightFrameRotateSlots

theorem flight_frame_rotate_linear (O : Rot) (u v : Slots) (z : ℂ) :
    rot O (u-v) = rot O u - rot O v ∧ rot O (z • u) = z • rot O u := by
  constructor
  · funext i
    simp only [flightFrameRotateSlots,Pi.sub_apply,map_sub,smul_sub,Finset.sum_sub_distrib]
  funext i
  simp only [flightFrameRotateSlots,Pi.smul_apply,map_smul,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem FlightFrameChange.rotate {U : Out} {V : In} {T : PairOp} {P Z : Split}
    (h : FlightFrameChange U V T P Z)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    {O : Rot} {Q : FrameOp}
    (hQ : ∀ u, frameRep (Q u).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp O (frameRep u.val))
    (hT : ∀ u : Pair, T (Q u.1,Q u.2) = (Q (T u).1,Q (T u).2)) (v : Slots) :
    run P (rot O v) = rot O (run P v) ∧ run Z (rot O v) = rot O (run Z v) := by
  have he : V (rot O v) = Q (V v) :=
    Subtype.ext (frameRep_ext ((flight_frame_rotate_in hV O v).trans (hQ _).symm))
  have hPair : T (V (rot O v),0) = (Q (T (V v,0)).1,Q (T (V v,0)).2) := by
    simpa only [he,map_zero] using hT (V v,0)
  rw [(h.2 _).1,(h.2 _).1,(h.2 _).2,(h.2 _).2,hPair]
  exact ⟨flight_frame_rotate_out hU O (hQ _),flight_frame_rotate_out hU O (hQ _)⟩

theorem flight_frame_rotate_move {P Z : Split} (O : Rot)
    (hP : ∀ v, run P (rot O v) = rot O (run P v))
    (hZ : ∀ v, run Z (rot O v) = rot O (run Z v))
    (R : Split) (l : ℝ) (u : Slots) :
    run (flightFrameMove P Z R l) (rot O u) - rot O (run (flightFrameMove P Z R l) u) =
      run (flightFrameTurn P) (run R (rot O (run P u)) - rot O (run R (run P u))) := by
  have hSub (v w : Slots) := (flight_frame_rotate_linear O v w 1).1
  have hSmul (z : ℂ) (v : Slots) := (flight_frame_rotate_linear O v v z).2
  have hTurn (v : Slots) : run (flightFrameTurn P) (rot O v) =
      rot O (run (flightFrameTurn P) v) := by
    rw [flight_frame_turn,flight_frame_turn,← hSmul Complex.I,hP,hSmul]
  have hMinus (v w : Slots) : run (flightFrameTurn P) (v-w) =
      run (flightFrameTurn P) v - run (flightFrameTurn P) w := by
    simpa using flight_frame_real_diff (flightFrameTurn P) v w 1
  rw [flight_frame_real_move,flight_frame_real_move,← hTurn,← hMinus,hSub,hSmul,hP,hZ,
    sub_sub_sub_cancel_right]

end QG.Scalar.Fields
