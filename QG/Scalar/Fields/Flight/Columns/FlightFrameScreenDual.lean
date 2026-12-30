import QG.Scalar.Fields.Flight.Columns.FlightFrameScreenOp
import QG.Scalar.Fields.Flight.Screen.FlightFrameScreenPair
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix
import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrixFlip
import QG.Scalar.Fields.Flight.Columns.FlightFrameBandExpansion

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

open Boson.TensorTests

theorem flight_frame_screen_dual {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (u : Slots) (v : amplitudeSpace) :
    (∑ i, ⟪u i,U v i⟫_ℂ) = ⟪V u,v⟫_ℂ := by
  rw [flight_frame_screen_pair (hV u) (hU v)]
  simp only [L2.inner_def, RCLike.inner_apply']

theorem flight_frame_screen_flip (u : Slots) :
    flightFrameAct flightFrameScreenOp (fun i => flightFrameJ (u i)) =
      (fun i => flightFrameJ (flightFrameAct flightFrameScreenOp u i)) := by
  funext i
  rw [flight_frame_act_flip, flight_frame_screen_op_exact.2.1]

theorem flight_frame_screen_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) :
    let P : Space3 → Mat := fun k => Matrix.of fun i j => screenCoordinate j k i
    FlightFrameMatrix I 0 (fun _ _ => flightFrameScreenOp) (fun _ _ => P) P := by
  intro P i j
  exact ⟨_, flight_frame_screen_expansion hI j i, fun _ _ _ _ _ => rfl⟩

end QG.Scalar.Fields
