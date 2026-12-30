import QG.Scalar.Fields.Flight.Corrections.FlightFrameRealMask
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolar
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowGenerator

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
local notation "Symbol" => Space3 → Space3 → ℂ

def flightFrameFrequencyOp (F : Symbol) (l : ℝ) : Block :=
  S * Matrix.diagonal (fun _ => flightFrameWindowOp F l)

theorem flight_frame_frequency_op (hI : IsOpen I)
    {F : E → Symbol} {f : Space3 → ℂ} (hF : FlightFrameDegree I 1 F f) :
    FlightFrameMatrix I 1 (fun t => flightFrameFrequencyOp (F t))
      (fun t x k => F t x k • flightFrameProjector k)
      (fun k => f k • flightFrameProjector k) := by
  intro i j
  have hScreen : FlightFramePrincipal I 0 (fun _ _ => S i j)
      (fun _ _ k => flightFrameProjector k i j) (fun k => flightFrameProjector k i j) :=
    flight_frame_screen_matrix hI i j
  have hWindow : FlightFramePrincipal I 1 (fun t => flightFrameWindowOp (F t)) F f :=
    ⟨_,hF.window hI,fun _ _ _ _ _ => rfl⟩
  have hProduct := hScreen.mul hWindow hI
  rw [zero_add] at hProduct
  refine hProduct.congr ?_ ?_ ?_
  · intro t _ l _
    exact Matrix.mul_diagonal _ _ i j
  · intro t _ x k _
    simp only [Matrix.smul_apply, smul_eq_mul, mul_comm]
  · intro k _
    simp only [Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, mul_comm]

theorem flight_frame_frequency_action {F : Symbol} {l : ℝ} {N : ℕ}
    (G : Component → Component → Fin (N+1) → Symbol) (u : Slots) :
    flightFrameAct S (flightFrameGeneratorOp l F G u) =
      (l:ℂ)^2 • flightFrameAct (flightFrameFrequencyOp F l) u +
        flightFrameAct S (fun i => ∑ j, flightFrameWindowSeriesOp l (G i j) (u j)) := by
  have hDiagonal :
      flightFrameAct (Matrix.diagonal (fun _ : Component => flightFrameWindowOp F l)) u =
        fun i => flightFrameWindowOp F l (u i) := by
    funext i
    rw [flightFrameAct, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.diagonal_apply_eq]
    · intro j _ hj
      rw [Matrix.diagonal_apply_ne' _ hj, zero_apply]
  change flightFrameAct S ((l:ℂ)^2 • (fun i => flightFrameWindowOp F l (u i)) +
    (fun i => ∑ j, flightFrameWindowSeriesOp l (G i j) (u j))) = _
  rw [(flight_frame_act_linear S _ _ 1).1,
    (flight_frame_act_linear S (fun i => flightFrameWindowOp F l (u i)) u ((l:ℂ)^2)).2,
    flightFrameFrequencyOp, flight_frame_act_mul, hDiagonal]

end QG.Scalar.Fields
