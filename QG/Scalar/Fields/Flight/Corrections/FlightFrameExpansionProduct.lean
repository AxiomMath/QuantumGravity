import QG.Scalar.Fields.Flight.Corrections.FlightFrameCollectSeries
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowProduct

/-! Product of two homogeneous expansions, retaining the flat
coefficient and the actual operator on the full Fourier space.
All accuracies use one sequence of corrections. -/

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

private theorem frame_polynomial_pair (hI : IsOpen I) (h : FlightFrameDegree I d F a)
    (g : FlightFrameDegree I e G b) :
    ∃ H : Coefficients,
      (∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = F t x k * G t x k) ∧
      (∀ j : ℕ, FlightFrameDegree I (d+e-j) (H j)
        (fun k => if j = 0 then a k * b k else 0)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ I → ∀ n : ℕ,
        FlightFrameApproximation K (2*n) (fun t l => W (F t) l ∘L W (G t) l)
          (flightFramePolynomial H n) := by
  obtain ⟨H,h₀,hD,hA⟩ := h.composition g hI
  refine ⟨H,h₀,hD,?_⟩
  intro K hK hKI n
  cases n with
  | zero =>
    refine ((hA K hK hKI 0).mono (by decide : 2*0 ≤ 2*(0+1))).trans ?_
    exact flight_frame_polynomial_truncate (fun i => (hD i).sep) hI hK hKI (by decide)
  | succ n => exact hA K hK hKI n

theorem FlightFrameExpansion.product_price (h : FlightFrameExpansion I d A U a)
    (g : FlightFrameExpansion I e B V b) (hI : IsOpen I) (hK : IsCompact K)
    (hKI : K ⊆ I) (n : ℕ) :
    FlightFrameApproximation K (2*n) (fun t l => A t l ∘L B t l)
      (fun t l => flightFramePolynomial U n t l ∘L flightFramePolynomial V n t l) := by
  obtain ⟨j,hPost⟩ := (h.moderate K hK hKI).post n
  have hB := flight_frame_polynomial_left g.sep hI hKI (n+j)
  obtain ⟨C,hC,hA⟩ := (flight_frame_polynomial_left h.sep hI hKI n).bounded hI hK hKI
  refine (hPost (g.price K hK hKI (n+j))).trans
    (((h.price K hK hKI n).pre hI hK hKI hB).trans ?_)
  exact (flight_frame_polynomial_truncate g.sep hI hK hKI (Nat.le_add_right n j)).post hC hA

theorem FlightFrameExpansion.compose (h : FlightFrameExpansion I d A U a)
    (g : FlightFrameExpansion I e B V b) (hI : IsOpen I) :
    ∃ H : Coefficients, FlightFrameExpansion I (d+e) (fun t l => A t l ∘L B t l) H (a*b) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = U 0 t x k * V 0 t x k := by
  choose J h₀ hD hA using fun i j => frame_polynomial_pair hI (h.degree i) (g.degree j)
  obtain ⟨H,hH₀,hH,hW⟩ := flight_frame_collect_series hI (J := J) hD
  refine ⟨H,⟨hH,fun K hK hKI => (h.moderate K hK hKI).compose (g.moderate K hK hKI),?_⟩,?_⟩
  · intro K hK hKI n
    have hSum := FlightFrameApproximation.sum (Finset.range n) fun i _ =>
      FlightFrameApproximation.sum (Finset.range n) fun j _ =>
        ((hA i j K hK hKI (n-(i+j))).shift (i+j)).mono (by omega : 2*n ≤ 2*(n-(i+j))+2*(i+j))
    refine (h.product_price g hI hK hKI n).trans
      ((FlightFrameApproximation.of_eq ?_).trans (hSum.trans (.of_eq ?_)))
    · intro t ht l hl
      simp only [flightFramePolynomial,ContinuousLinearMap.finsetSum_comp,
        ContinuousLinearMap.comp_finsetSum,ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul,Finset.smul_sum,smul_smul,Nat.mul_add,pow_add]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    exact fun t ht l _ => hW t (hKI ht) l n
  rw [hH₀]
  exact h₀ 0 0

end QG.Scalar.Fields
