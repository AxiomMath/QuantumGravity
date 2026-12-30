import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLogExpansion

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}


local notation "Ix" => Bool × Component

theorem flight_frame_log_rows (hI : IsOpen I) {p q : E → Function3}
    (hp : FlightFrameCoefficient I p) (hq : FlightFrameCoefficient I q) (s : ℝ) :
    let A := fun t => flightFrameTangentBlocks (flightFrameLogEntry (p t)) (flightFrameLogEntry (q t))
    let f := fun i => (s * flightFrameScale i) • p
    let g := fun i => (s * flightFrameScale i) • q
    ∃ B : (Ix) → (Ix) → Coefficients,
      (∀ i j, FlightFrameExpansion I 0 (fun t _ => (s:ℂ) • A t i j) (B i j) 0) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ (v : (Ix) → ℂ) i,
        ∑ j, B i j 0 t x k * v j = flightFrameTangentSymbol f g t x v i := by
  intro A f g
  classical
  have hLog {r : E → Function3} (hr : FlightFrameCoefficient I r) (i j : Component) :
      ∃ C : Coefficients,
        FlightFrameExpansion I 0 (fun t _ => (s : ℂ) • flightFrameLogEntry (r t) i j) C 0 ∧
        ∀ t ∈ I, ∀ x k, k ≠ 0 → C 0 t x k =
          if i = j then ((((s * flightFrameScale i) • r) t x : ℝ) : ℂ) else 0 := by
    obtain ⟨C, hC, hC₀⟩ := flight_frame_log_expansion hI hr i j
    refine ⟨fun n t x k => (s : ℂ) * C n t x k,
      (hC.scale hI (s : ℂ)).congr (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
    · intro k hk
      simp
    · intro t ht x k hk
      change (s : ℂ) * C 0 t x k = _
      rw [hC₀ t ht x k hk]
      by_cases hij : i = j <;> simp [hij, Pi.smul_apply, smul_eq_mul, mul_assoc]
  choose P hP hP₀ using hLog hp
  choose Q hQ hQ₀ using hLog hq
  let B (i j : Ix) : Coefficients :=
    if i.1 = j.1 then P i.2 j.2 else if i.1 then Q i.2 j.2 else 0
  refine ⟨B, ?_, ?_⟩
  · intro i j
    by_cases hij : i.1 = j.1
    · simpa only [A, flightFrameTangentBlocks, B, ite_eq_left hij] using hP i.2 j.2
    · by_cases hi : i.1
      · simpa only [A, flightFrameTangentBlocks, B, ite_eq_right hij, ite_eq_left hi] using hQ i.2 j.2
      · have hZero : (s : ℂ) • (0 : Op) = 0 := smul_zero (A := Op) (s : ℂ)
        simp only [A, flightFrameTangentBlocks, B, ite_eq_right hij, ite_eq_right hi, hZero]
        exact FlightFrameExpansion.zero hI
  · intro t ht x k hk v i
    have hRow (C : Component → Component → Coefficients) (z : ℂ) (a : Component) (b : Bool)
        (hC : ∀ j, C a j 0 t x k = if a = j then z else 0) :
        (∑ j : Component, C a j 0 t x k * v (b, j)) = z * v (b, a) := by
      simp only [hC, ite_mul, zero_mul, Fintype.sum_ite_eq]
    rcases i with ⟨b, a⟩
    cases b with
    | false =>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, B, Bool.false_eq_true, ite_false,
        ite_true, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        flightFrameTangentSymbol, add_zero]
      exact hRow P (f a t x) a false (fun j => hP₀ a j t ht x k hk)
    | true =>
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, B, Bool.true_eq_false, ite_false,
        ite_true, flightFrameTangentSymbol]
      exact congrArg₂ (· + ·)
        (hRow P (f a t x) a true (fun j => hP₀ a j t ht x k hk))
        (hRow Q (g a t x) a false (fun j => hQ₀ a j t ht x k hk))

end QG.Scalar.Fields
