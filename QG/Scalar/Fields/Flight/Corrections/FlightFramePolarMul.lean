import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogRow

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

theorem flight_frame_polar_mul (ψ : ℝ) {k : Space3} (hk : k ≠ 0) (s b : Bool) :
    let P := flightFrameProjector k
    let U := flightFramePolar ψ k s b
    P * U = U ∧ U * P = U ∧ U = flightFramePolar ψ k b s := by
  intro P U
  let D : Mat := Matrix.diagonal (flightFramePolarWeight ψ s b)
  have h := flight_frame_polar_projector ψ k s b
  have hLeft : U = P * D := h.2.1
  have hRight : U = D * P := h.1
  have hSquare : P * P = P := flight_frame_projector_square hk
  refine ⟨?_, ?_, ?_⟩
  · rw [hLeft, ← Matrix.mul_assoc, hSquare]
  · rw [hRight, Matrix.mul_assoc, hSquare]
  · change flightFramePolar ψ k s b = flightFramePolar ψ k b s
    simp only [flightFramePolar, flightFramePolarWeight, eq_comm]

open private screenCoordinate_conj_neg from QG.Scalar.Geometry.Normalization.Blocks

theorem flight_frame_projector_reflect (k : Space3) :
    (flightFrameProjector (-k)).map conj = flightFrameProjector k := by
  apply Matrix.ext
  intro i j
  exact screenCoordinate_conj_neg j i k

theorem flight_frame_polar_one (k : Space3) (s : Bool) :
    flightFramePolar 1 k false s = if s then 0 else flightFrameProjector k := by
  have hWeight (i : Component) :
      flightFramePolarWeight 1 false s i = if s then 0 else 1 := by
    rw [flight_frame_polar_weight one_pos]
    cases s <;> norm_num
  apply Matrix.ext
  intro i j
  change flightFramePolarWeight 1 false s i * screenCoordinate j k i =
    (if s then (0 : Mat) else flightFrameProjector k) i j
  cases s <;> simp [hWeight, flightFrameProjector]

end QG.Scalar.Fields
