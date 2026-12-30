import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFrameDegreeJet
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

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

theorem FlightFrameExpansion.flip (h : FlightFrameExpansion I d A U a)
    (hI : IsOpen I) :
    FlightFrameExpansion I d (fun t l => flightFrameFlip (A t l))
      (fun j t x k => conj (U j t x (-k))) (fun k => conj (a (-k))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    refine (h.degree j).mate.congr (fun _ _ _ _ _ => rfl) ?_
    intro k hk
    by_cases hj : j = 0 <;> simp [hj]
  · intro K hK hKI
    obtain ⟨r, C, hC, hBound⟩ := h.moderate K hK hKI
    exact ⟨r, C, hC, fun t ht l hl => by
      simpa only [LinearIsometry.norm_map] using hBound t ht l hl⟩
  · intro K hK hKI n
    refine (h.price K hK hKI n).flip.trans (.of_eq ?_)
    intro t ht l hl
    have hWindow (j : ℕ) : flightFrameFlip (W (U j t) l) =
        W (fun x k => conj (U j t x (-k))) l := by
      apply ContinuousLinearMap.ext
      intro u
      rw [flight_frame_flip_apply,
        (h.sep j).window_mate hI (hKI ht) l flight_frame_J.1, flight_frame_J.1.2.2.1]
    unfold flightFramePolynomial
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [flight_frame_flip_scale, map_pow, map_inv₀, Complex.conj_ofReal, hWindow]

end QG.Scalar.Fields
