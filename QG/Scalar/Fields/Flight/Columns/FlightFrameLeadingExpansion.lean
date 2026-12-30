import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion
import QG.Scalar.Fields.Flight.Columns.FlightFrameDegreeUnique

/-! A single homogeneous window and the extraction of the next
coefficient after an operator cancellation. -/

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

def flightFrameLeading (F : E → Symbol) (j : ℕ) : E → Symbol :=
  if j = 0 then F else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem flight_frame_leading_succ (F : E → Symbol) (n : ℕ) (t : E) (l : ℝ) :
    flightFramePolynomial (flightFrameLeading F) (n+1) t l = W (F t) l := by
  rw [flight_frame_polynomial_tail]
  simp only [flightFrameLeading,flightFramePolynomial,Nat.succ_ne_zero,ite_true,ite_false,
    Pi.zero_apply,flight_frame_window_zero]
  apply ContinuousLinearMap.ext
  intro u
  simp only [add_apply,smul_apply,sum_apply,zero_apply,smul_zero,Finset.sum_const_zero,add_zero]

theorem FlightFrameDegree.expansion (h : FlightFrameDegree I d F a)
    (hI : IsOpen I) (hB : ∀ K : Set E, IsCompact K → K ⊆ I → FlightFrameModerate K A)
    (hP : ∀ K : Set E, IsCompact K → K ⊆ I → ∀ m : ℕ,
      FlightFrameApproximation K m A (fun t => W (F t))) :
    FlightFrameExpansion I d A (flightFrameLeading F) a := by
  have hd (j : ℕ) : FlightFrameDegree I (d-j) (flightFrameLeading F j)
      (if j = 0 then a else 0) := by
    by_cases hj : j = 0
    · simpa [flightFrameLeading,hj] using h
    simp only [flightFrameLeading,ite_eq_right hj]
    exact FlightFrameDegree.zero
  refine ⟨hd,hB,?_⟩
  intro K hK hKI n
  refine (hP K hK hKI (2*n)).trans ?_
  have eq (j : ℕ) : FlightFrameApproximation K (2*n) (fun t => W (F t))
      (flightFramePolynomial (flightFrameLeading F) (j+1)) := by
    exact FlightFrameApproximation.of_eq fun t _ l _ => (flight_frame_leading_succ F j t l).symm
  exact (eq n).trans (flight_frame_polynomial_truncate (fun i => (hd i).sep)
    hI hK hKI (Nat.le_succ n))

theorem FlightFrameDegree.window (h : FlightFrameDegree I d F a) (hI : IsOpen I) :
    FlightFrameExpansion I d (fun t => W (F t)) (flightFrameLeading F) a := by
  apply h.expansion hI _ (fun _ _ _ _ => .refl ..)
  intro K hK hKI
  obtain ⟨C,hC,hB⟩ := (h.sep.leftForm hI hKI).bounded hI hK hKI
  exact .of_bound hC hB

theorem FlightFrameExpansion.unique_zero (h : FlightFrameExpansion I d A U a)
    (hI : IsOpen I) {m : ℕ} (hm : 0 < m) (hK : IsCompact K) (hKI : K ⊆ I)
    (hA : FlightFrameApproximation K m A 0) {t : E} (ht : t ∈ K) :
    ∀ x k, k ≠ 0 → U 0 t x k = 0 :=
  h.leading.unique_zero hI (by decide : 0 < 1)
    (((h.first hK hKI).symm.mono (by decide : 1 ≤ 2)).trans (hA.mono hm)) (hKI ht) ht

theorem FlightFrameExpansion.cancel (h : FlightFrameExpansion I d A U a)
    (hI : IsOpen I) (hA : ∀ K : Set E, IsCompact K → K ⊆ I →
      FlightFrameApproximation K 1 A 0) :
    FlightFrameExpansion I (d-1) (fun t l => (l:ℂ)^2 • A t l)
      (fun j => U (j+1)) 0 := by
  apply h.tail
  intro t ht
  exact h.unique_zero hI zero_lt_one isCompact_singleton (singleton_subset_iff.mpr ht)
    (hA _ isCompact_singleton (singleton_subset_iff.mpr ht)) (mem_singleton t)

end QG.Scalar.Fields
