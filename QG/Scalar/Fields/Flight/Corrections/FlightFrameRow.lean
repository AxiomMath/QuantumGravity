import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealAct
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogPair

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

local notation "Ix" => Bool × Component
local notation "Doubled" => (Ix) → FourierLp
local notation "JointOp" => (Doubled) →L[ℂ] (Doubled)
local notation "PairOp" => (amplitudeSpace × amplitudeSpace) →L[ℝ] (amplitudeSpace × amplitudeSpace)

attribute [local instance] flightFrameTopology frameTangentTopology

def flightFrameRow (L : Bool → JointOp) (a s : Bool) : Block :=
  S * Matrix.of (fun i j => flightFrameBlock (L s) (a,i) (false,j)) * S

theorem flight_frame_row {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) {A B : FrameOp} {L : Bool → JointOp}
    (hT : ∀ u : Doubled, NormedSpace.exp (flightFrameTangentOp (-A) (-B)) (flightFrameProjectPair V u) =
      flightFrameProjectPair V (L false u + L true (fun i => flightFrameJ (u i))))
    (u : Slots) :
    let T := NormedSpace.exp (flightFrameTangentOp (-A) (-B))
    flightFrameRealAct (flightFrameRow L false) u = U (T (V u,0)).1 ∧
    flightFrameRealAct (flightFrameRow L true) u = U (T (V u,0)).2 := by
  intro T
  let J (q : Slots) : Slots := fun i => flightFrameJ (q i)
  let w := flightFrameAct S u
  let lift (q : Slots) : Doubled := fun i => if i.1 then 0 else q i.2
  let R (a s : Bool) : Block := Matrix.of (fun i j => flightFrameBlock (L s) (a,i) (false,j))
  have hVu : V w = V u := by
    change V (flightFrameAct S u) = V u
    rw [flight_frame_screen_op hU hV, hVU]
  have hProject : flightFrameProjectPair V (lift w) = (V u,0) := by
    change (V w,V (0 : Slots)) = (V u,0)
    rw [hVu, map_zero]
  have hLiftJ : (fun i => flightFrameJ (lift w i)) = lift (J w) := by
    funext i
    rcases i with ⟨a,j⟩
    cases a <;> simp [lift, J]
  have hAct (a s : Bool) (q : Slots) :
      flightFrameAct (R a s) q = fun i => L s (lift q) (a,i) := by
    funext i
    have h := congrArg (fun (F : JointOp) => F (lift q) (a,i)) (flight_frame_blocks_eta (L s))
    change flightFrameBlocks (flightFrameBlock (L s)) (lift q) (a,i) = L s (lift q) (a,i) at h
    simpa only [flight_frame_blocks_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      lift, Bool.false_eq_true, ite_false, ite_true, map_zero, Finset.sum_const_zero, zero_add,
      flightFrameAct, R, Matrix.of_apply] using h
  have hScreenJ : flightFrameAct S (J u) = J w := flight_frame_screen_flip u
  let result := L false (lift w) + L true (lift (J w))
  have hRow (a : Bool) :
      flightFrameRealAct (flightFrameRow L a) u = U (V (fun i => result (a,i))) := by
    change flightFrameAct (S * R a false * S) u +
      flightFrameAct (S * R a true * S) (J u) = _
    simp only [flight_frame_act_mul, hScreenJ]
    change flightFrameAct S (flightFrameAct (R a false) w) +
      flightFrameAct S (flightFrameAct (R a true) (J w)) = _
    rw [← (flight_frame_act_linear S _ _ 1).1, hAct, hAct, flight_frame_screen_op hU hV]
    apply congrArg (fun q : Slots => U (V q))
    funext i
    simp only [result, Pi.add_apply]
  have hPair := hT (lift w)
  change T (flightFrameProjectPair V (lift w)) =
    flightFrameProjectPair V (L false (lift w) + L true (fun i => flightFrameJ (lift w i))) at hPair
  rw [hProject, hLiftJ, flight_frame_project_pair] at hPair
  exact ⟨(hRow false).trans (congrArg (fun p => U p.1) hPair).symm,
    (hRow true).trans (congrArg (fun p => U p.2) hPair).symm⟩

end QG.Scalar.Fields
