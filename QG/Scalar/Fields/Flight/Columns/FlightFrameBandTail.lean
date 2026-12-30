import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFramePreExpansion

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

theorem FlightFrameExpansion.band_tail (h : FlightFrameExpansion I d A U a)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    FlightFrameApproximation K m A (fun t l => flightFrameBandCut l ∘L A t l) := by
  have hCut := (flight_frame_cut_gradient hI).1
  have hIdCut : FlightFrameApproximation K (2 * m)
      (fun _ _ => ContinuousLinearMap.id ℂ FourierLp) (fun _ l => flightFrameBandCut l) :=
    ((flight_frame_identity_expansion hI).price K hK hKI m).trans
      (hCut.price K hK hKI m).symm
  have hId := flight_frame_identity_expansion hI
  simpa only [ContinuousLinearMap.id_comp] using
    (hIdCut.mono (by omega : m ≤ 2*m)).pre_expansion
      (hId.moderate K hK hKI) (hCut.moderate K hK hKI) h hI hK hKI

end QG.Scalar.Fields
