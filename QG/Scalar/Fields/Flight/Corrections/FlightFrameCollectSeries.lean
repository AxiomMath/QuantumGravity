import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTriangleProduct

/-! Collect the independent Taylor expansions in a composite.
For each total degree only finitely many indices contribute. -/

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

theorem flight_frame_collect_series (hI : IsOpen I) {J : ℕ → ℕ → Coefficients}
    (h : ∀ i j k : ℕ, FlightFrameDegree I ((d-i)+(e-j)-k) (J i j k)
      (fun p => if k = 0 then (if i = 0 then a else 0) p * (if j = 0 then b else 0) p
        else 0)) :
    ∃ H : Coefficients, H 0 = J 0 0 0 ∧
      (∀ r : ℕ, FlightFrameDegree I (d+e-r) (H r) (if r = 0 then a*b else 0)) ∧
      ∀ t ∈ I, ∀ l : ℝ, ∀ n : ℕ,
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ((l:ℂ)⁻¹)^(2*(i+j)) •
          flightFramePolynomial (J i j) (n-(i+j)) t l) = flightFramePolynomial H n t l := by
  let D (r i j : ℕ) := if i+j ≤ r then J i j (r-(i+j)) else 0
  let H (r : ℕ) (t : E) (x k : Space3) :=
    ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1), D r i j t x k
  let c (r : ℕ) := if r = 0 then a*b else 0
  have hD (r i : ℕ) (hi : i ∈ Finset.range (r+1)) (j : ℕ) (hj : j ∈ Finset.range (r+1)) :
      FlightFrameDegree I (d+e-r) (D r i j) (c r) := by
    rw [Finset.mem_range] at hi hj
    unfold D
    split_ifs with hr
    · have he : d+e-(r:ℝ) = (d-i)+(e-j)-((r-(i+j):ℕ):ℝ) := by
        rw [Nat.cast_sub hr,Nat.cast_add]
        ring
      rw [he]
      refine (h i j (r-(i+j))).congr (fun _ _ _ _ _ => rfl) ?_
      intro p hp
      by_cases hk : r = 0
      · have hi₀ : i = 0 := by omega
        have hj₀ : j = 0 := by omega
        simp [c,hk,hi₀,hj₀]
      by_cases hi₀ : i = 0
      · by_cases hj₀ : j = 0
        · simp [c,hk,hi₀,hj₀]
        simp [c,hk,hj₀]
      simp [c,hk,hi₀]
    have hk : r ≠ 0 := by omega
    rw [show c r = 0 from ite_eq_right hk]
    exact FlightFrameDegree.zero
  have innerRow (r i : ℕ) (hi : i ∈ Finset.range (r+1)) :=
    FlightFrameDegree.sum (Finset.range (r+1)) (hD r i hi)
  refine ⟨H,?_,?_,?_⟩
  · funext t x k
    simp [H,D]
  · intro r
    refine (FlightFrameDegree.sum (Finset.range (r+1)) (innerRow r)).congr
      (fun _ _ _ _ _ => rfl) ?_
    intro k hk
    by_cases hr : r = 0 <;> simp [c,hr]
  intro t ht l n
  have hW (r i j : ℕ) : W (D r i j t) l =
      if i+j ≤ r then W (J i j (r-(i+j)) t) l else 0 := by
    unfold D
    split_ifs
    · rfl
    exact flight_frame_window_zero l
  have he (r : ℕ) : W (H r t) l =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        if i+j ≤ r then W (J i j (r-(i+j)) t) l else 0 := by
    unfold H
    rw [flight_frame_window_sum _ (fun i hi => (innerRow r i hi).sep) hI ht]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [flight_frame_window_sum _ (fun j hj => (hD r i hi j hj).sep) hI ht]
    exact Finset.sum_congr rfl fun j _ => hW r i j
  unfold flightFramePolynomial
  simp only [he]
  exact flight_frame_triangle_product (l:ℂ)⁻¹ n (fun i j r => W (J i j r t) l)

end QG.Scalar.Fields
