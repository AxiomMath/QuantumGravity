import QG.Scalar.Fields.Flight.Columns.FlightFrameLeadingExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFrameCutEstimate
import QG.Scalar.Fields.Flight.Columns.FlightFrameCutPower

/-! Apply the annular expansion to the very same sharp window as
the physical differentiable data. This includes both half powers. -/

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

theorem flight_frame_cut_expansion (hI : IsOpen I)
    (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (h : FlightFrameHomogeneous d a) (hd : |d| ≤ 1) :
    FlightFrameExpansion I d (fun _ l => flightFrameMomentumOp (flightFrameCutMultiplier a l))
      (flightFrameLeading (fun _ _ => a)) a := by
  obtain ⟨C,hC,hA⟩ := flight_frame_cut_power ha h hd
  apply (FlightFrameDegree.momentum ha h).expansion hI
  · intro K hK hKI
    refine ⟨1,C,hC,?_⟩
    intro t ht l hl
    exact (flight_frame_momentum_op (hA l hl).1 (hA l hl).2.1).1
  exact fun K _ _ m => flight_frame_cut_estimate K ha hC hA m

end QG.Scalar.Fields
