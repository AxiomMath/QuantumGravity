import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionFlip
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

theorem flight_frame_high_pair (hI : IsOpen I) {p : E → Function3}
    (hp : FlightFrameCoefficient I p) (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    {m : ℕ} (hm : 1 ≤ m) :
    let P := fun t => flightFramePositionOp (fun x => (p t x : ℂ))
    let M := flightFrameMomentumOp (flightFrameAngularHigh a m)
    let N := flightFrameMomentumOp (fun k => conj (flightFrameAngularHigh a m k))
    ∃ U V : Coefficients,
      FlightFrameExpansion I (-(m:ℝ)) (fun t l => (l:ℂ)^(2*m) • (P t ∘L flightFrameFlip M)) U 0 ∧
      FlightFrameExpansion I (-(m:ℝ)) (fun t l => (l:ℂ)^(2*m) • (N ∘L P t)) V 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 →
        U 0 t x k = (p t x : ℂ) * conj (flightFrameAngularSymbol a m (-k)) ∧
        V 0 t x k = conj (flightFrameAngularSymbol a m k) * (p t x : ℂ) := by
  intro P M N
  have hP := (FlightFrameAtInfinity.vanishing hp).expansion hI
  have hM := flight_frame_high_expansion hI ha hm
  obtain ⟨U, hU, hU₀⟩ := hP.compose (hM.flip hI) hI
  let c : Space3 → ℂ := fun k => conj (a k)
  have hc : ContDiffOn ℝ ∞ c {0}ᶜ := Complex.conjCLE.contDiff.comp_contDiffOn ha
  have hHigh : flightFrameAngularHigh c m = fun k => conj (flightFrameAngularHigh a m k) := by
    funext k
    by_cases hk : 1 ≤ ‖k‖
    · simp only [flightFrameAngularHigh, ite_eq_left hk, c, map_div₀, map_pow, Complex.conj_ofReal]
    · simp only [flightFrameAngularHigh, ite_eq_right hk, map_zero]
  have hSymbol (k : Space3) : flightFrameAngularSymbol c m k = conj (flightFrameAngularSymbol a m k) := by
    simp only [flightFrameAngularSymbol, c, map_div₀, map_pow, Complex.conj_ofReal]
  obtain ⟨V, hV, hV₀⟩ := (flight_frame_high_expansion hI hc hm).compose hP hI
  rw [zero_add] at hU
  rw [add_zero] at hV
  refine ⟨U, V, hU.congr ?_ (fun _ _ _ _ _ _ => rfl) ?_,
    hV.congr ?_ (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
  · intro t ht l hl
    change (l : ℂ) ^ (2 * m) • (P t ∘L flightFrameFlip M) =
      P t ∘L flightFrameFlip ((l : ℂ) ^ (2 * m) • M)
    rw [flight_frame_flip_scale, map_pow, Complex.conj_ofReal, ContinuousLinearMap.comp_smul]
  · intro k hk
    simp
  · intro t ht l hl
    change (l : ℂ) ^ (2 * m) • (N ∘L P t) =
      ((l : ℂ) ^ (2 * m) • flightFrameMomentumOp (flightFrameAngularHigh c m)) ∘L P t
    rw [hHigh, ContinuousLinearMap.smul_comp]
  · intro k hk
    simp
  · intro t ht x k hk
    exact ⟨by simpa only [flightFrameLeading, ite_true] using hU₀ t ht x k hk,
      by simpa only [flightFrameLeading, ite_true, hSymbol] using hV₀ t ht x k hk⟩

end QG.Scalar.Fields
