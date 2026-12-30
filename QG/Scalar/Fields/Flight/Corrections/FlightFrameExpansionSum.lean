import QG.Scalar.Fields.Flight.Columns.FlightFrameLeadingExpansion

/-! Finite block rows. Both the spatial coefficients and the
flat ones are summed in the order of the physical matrices. -/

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

namespace FlightFrameExpansion

theorem congr (h : FlightFrameExpansion I d A U a)
    (hA : ∀ t ∈ I, ∀ l, 2 ≤ l → B t l = A t l)
    (hU : ∀ j, ∀ t ∈ I, ∀ x k, k ≠ 0 → V j t x k = U j t x k)
    (ha : ∀ k, k ≠ 0 → b k = a k) : FlightFrameExpansion I d B V b := by
  refine ⟨?_,?_,?_⟩
  · intro j
    refine (h.degree j).congr (hU j) ?_
    intro k hk
    by_cases hj : j = 0 <;> simp [hj,ha k hk]
  · intro K hK hKI
    obtain ⟨m,C,hC,hB⟩ := h.moderate K hK hKI
    exact ⟨m,C,hC,fun t ht l hl => (hA t (hKI ht) l hl) ▸ hB t ht l hl⟩
  intro K hK hKI n
  refine (FlightFrameApproximation.of_eq (fun t ht => hA t (hKI ht))).trans
    ((h.price K hK hKI n).trans (.of_eq ?_))
  intro t ht l hl
  exact Finset.sum_congr rfl fun j _ => congrArg (((l:ℂ)⁻¹)^(2*j) • ·)
    (flight_frame_window_congr (hU j t (hKI ht)) l).symm

theorem zero (hI : IsOpen I) : FlightFrameExpansion I d 0 0 0 := by
  have h := (FlightFrameDegree.zero (d := d)).window hI
  refine h.congr (fun _ _ l _ => (flight_frame_window_zero l).symm) ?_ (fun _ _ => rfl)
  intro j t ht x k hk
  simp [flightFrameLeading]

theorem sum {ι : Type*} (s : Finset ι)
    {X : ι → E → ℝ → Op} {H : ι → ℕ → E → Symbol} {c : ι → Space3 → ℂ}
    (hI : IsOpen I) (h : ∀ i ∈ s, FlightFrameExpansion I d (X i) (H i) (c i)) :
    FlightFrameExpansion I d (fun t l => ∑ i ∈ s, X i t l)
      (fun j t x k => ∑ i ∈ s, H i j t x k) (fun k => ∑ i ∈ s, c i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero hI
  | @insert i s hi ih =>
    have h' := (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hI
    simp only [Finset.sum_insert hi]
    exact h'

end FlightFrameExpansion

end QG.Scalar.Fields
