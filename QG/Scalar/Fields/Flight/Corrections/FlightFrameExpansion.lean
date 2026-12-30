import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Columns.FlightFramePolynomial
import QG.Scalar.Fields.Flight.Corrections.FlightFrameModerate

/-! Homogeneous expansions on all compact parts of a signed
chart. The polynomial bound on the full space allows the sharp
restoration weights and the rescaling to the next degree. -/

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

structure FlightFrameExpansion (I : Set E) (d : ℝ) (A : Operator) (U : Coefficients)
    (a : Space3 → ℂ) : Prop where
  degree : ∀ j : ℕ, FlightFrameDegree I (d-j) (U j) (if j = 0 then a else 0)
  moderate : ∀ K : Set E, IsCompact K → K ⊆ I → FlightFrameModerate K A
  price : ∀ K : Set E, IsCompact K → K ⊆ I → ∀ n : ℕ,
    FlightFrameApproximation K (2*n) A (flightFramePolynomial U n)

namespace FlightFrameExpansion

theorem leading (h : FlightFrameExpansion I d A U a) : FlightFrameDegree I d (U 0) a := by
  simpa only [Nat.cast_zero,sub_zero,ite_true] using h.degree 0

theorem sep (h : FlightFrameExpansion I d A U a) (j : ℕ) :
    FlightFrameSeparable I (U j) (if j = 0 then a else 0) :=
  (h.degree j).sep

theorem first (h : FlightFrameExpansion I d A U a) (hK : IsCompact K) (hKI : K ⊆ I) :
    FlightFrameApproximation K 2 A (fun t => W (U 0 t)) := by
  refine (h.price K hK hKI 1).trans (.of_eq ?_)
  intro t _ l _
  simp [flightFramePolynomial]

theorem tail (h : FlightFrameExpansion I d A U a)
    (h₀ : ∀ t ∈ I, ∀ x k, k ≠ 0 → U 0 t x k = 0) :
    FlightFrameExpansion I (d-1) (fun t l => (l:ℂ)^2 • A t l)
      (fun j => U (j+1)) 0 := by
  refine ⟨?_,fun K hK hKI => (h.moderate K hK hKI).up,?_⟩
  · intro j
    have hd : d-1-j = d-((j+1:ℕ):ℝ) := by push_cast; ring
    rw [hd,ite_self]
    simpa only [Nat.succ_ne_zero,ite_false] using h.degree (j+1)
  intro K hK hKI n
  refine (h.price K hK hKI (n+1)).up.trans (.of_eq ?_)
  intro t ht l hl
  have hW : W (U 0 t) l = 0 :=
    (flight_frame_window_congr (L := 0) (h₀ t (hKI ht)) l).trans (flight_frame_window_zero l)
  have hl₀ : (l:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [flight_frame_polynomial_tail,hW,zero_add,smul_smul,inv_pow,mul_inv_cancel₀
    (pow_ne_zero _ hl₀),one_smul]

theorem add (h : FlightFrameExpansion I d A U a) (g : FlightFrameExpansion I d B V b)
    (hI : IsOpen I) :
    FlightFrameExpansion I d (fun t l => A t l + B t l)
      (fun j t x k => U j t x k + V j t x k) (a+b) := by
  refine ⟨?_,fun K hK hKI => (h.moderate K hK hKI).add (g.moderate K hK hKI),?_⟩
  · intro j
    refine ((h.degree j).add (g.degree j)).congr (fun _ _ _ _ _ => rfl) ?_
    intro k hk
    by_cases hj : j = 0 <;> simp [hj]
  intro K hK hKI n
  refine ((h.price K hK hKI n).add (g.price K hK hKI n)).trans (.of_eq ?_)
  intro t ht l hl
  unfold flightFramePolynomial
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [(h.sep j).window_add (g.sep j) hI (hKI ht),smul_add]

end FlightFrameExpansion

end QG.Scalar.Fields
