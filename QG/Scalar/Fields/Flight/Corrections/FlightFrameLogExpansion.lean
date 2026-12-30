import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogEntry
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionScale
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionRow
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion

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

theorem flight_frame_log_expansion (hI : IsOpen I) {p : E → Function3}
    (hp : FlightFrameCoefficient I p) (i j : Component) :
    ∃ H : Coefficients, FlightFrameExpansion I 0
      (fun t _ => flightFrameLogEntry (p t) i j) H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k =
        if i = j then ((flightFrameScale i * p t x : ℝ) : ℂ) else 0 := by
  let f (a : Component) (t : E) (x : Space3) := flightFrameScale a * p t x
  let D (a : Component) (t : E) : Op := flightFramePositionOp (fun x => (f a t x : ℂ))
  let P : Op := flightFrameMomentumOp (fun k => screenCoordinate j k i)
  have hD (a : Component) : FlightFrameExpansion I 0 (fun t _ => D a t)
      (flightFrameLeading (fun t x _ => (f a t x : ℂ))) (fun _ => 0) := by
    have hCoeff : FlightFrameCoefficient I (f a) := hp.scale (flightFrameScale a)
    simpa only [D, Complex.ofReal_zero] using (FlightFrameAtInfinity.vanishing hCoeff).expansion hI
  let L : Coefficients := if i = j then flightFrameLeading (fun t x _ => (f i t x : ℂ)) else 0
  have hDiag : FlightFrameExpansion I 0 (fun t _ => if i = j then D i t else 0) L (fun _ => 0) := by
    by_cases hij : i = j
    · simpa only [L, ite_eq_left hij] using hD i
    · simp only [L, ite_eq_right hij]
      exact FlightFrameExpansion.zero hI
  have hP := flight_frame_screen_expansion hI j i
  obtain ⟨R, hR, hR₀⟩ := (hD i).compose hP hI
  obtain ⟨S, hS, hS₀⟩ := hP.compose (hD j) hI
  simp only [zero_add] at hR hS
  have hSum := (hDiag.add hR hI).add (hS.scale hI (-1)) hI
  let H : Coefficients := fun n t x k => L n t x k + R n t x k + (-1 : ℂ) * S n t x k
  refine ⟨H, hSum.congr ?_ (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
  · intro t ht l hl
    change (if i = j then D i t else 0) + D i t ∘L P - P ∘L D j t =
      ((if i = j then D i t else 0) + D i t ∘L P) + (-1 : ℂ) • (P ∘L D j t)
    rw [sub_eq_add_neg]
    exact congrArg (fun B : Op => ((if i = j then D i t else 0) + D i t ∘L P) + B)
      (neg_one_smul ℂ (P ∘L D j t)).symm
  · intro k hk
    simp
  · intro t ht x k hk
    have hL : L 0 t x k = if i = j then (f i t x : ℂ) else 0 := by
      by_cases hij : i = j <;> simp [L, hij, flightFrameLeading]
    have hCancel : (f i t x : ℂ) * screenCoordinate j k i =
        screenCoordinate j k i * (f j t x : ℂ) := by
      rcases i with ⟨a, b⟩ | i <;> rcases j with ⟨c, d⟩ | j <;>
        simp [f, flightFrameScale, screenCoordinate, mul_comm]
    change L 0 t x k + R 0 t x k + (-1 : ℂ) * S 0 t x k = _
    rw [hL, hR₀ t ht x k hk, hS₀ t ht x k hk]
    simp only [flightFrameLeading, ite_true, hCancel, neg_one_mul, add_neg_cancel_right]
    rfl

end QG.Scalar.Fields
