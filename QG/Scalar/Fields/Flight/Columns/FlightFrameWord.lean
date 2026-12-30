import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentPosition
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments

/-! Ordered scalar factors in the physical screen, its compressed
adjustments and their transposes. Grade n counts n powers of inverse
frequency. There is no differentiability requirement on a raw
multiplier at zero or at the high-frequency cutoff. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {n m : ℕ}

inductive FlightFrameWord (I : Set E) : ℕ → (E → Op) → Prop where
  | zero (n : ℕ) : FlightFrameWord I n (fun _ => 0)
  | start {A a : Space3 → ℂ} {n : ℕ} (h : FlightFrameBandMultiplier A a n) :
      FlightFrameWord I n (fun _ => flightFrameMomentumOp A)
  | lower {A : E → Op} {n m : ℕ} (h : FlightFrameWord I n A) (hle : m ≤ n) :
      FlightFrameWord I m A
  | add {A B : E → Op} {n : ℕ} (h : FlightFrameWord I n A) (g : FlightFrameWord I n B) :
      FlightFrameWord I n (fun t => A t + B t)
  | scale {A : E → Op} {n : ℕ} (h : FlightFrameWord I n A) {c : ℝ} (hc : |c| ≤ 1) :
      FlightFrameWord I n (fun t => (c:ℂ) • A t)
  | position {A : E → Op} {n : ℕ} (h : FlightFrameWord I n A)
      {f : E → Function3} (hf : FlightFrameCoefficient I f) :
      FlightFrameWord I n (fun t => flightFramePositionOp (fun x => (f t x : ℂ)) ∘L A t)
  | momentum {A : E → Op} {n : ℕ} (h : FlightFrameWord I n A)
      {B b : Space3 → ℂ} {j : ℕ} (hb : FlightFrameBandMultiplier B b j) :
      FlightFrameWord I (n+j) (fun t => flightFrameMomentumOp B ∘L A t)

theorem FlightFrameWord.sum {ι : Type*} (s : Finset ι) {A : ι → E → Op}
    (h : ∀ i ∈ s, FlightFrameWord I n (A i)) :
    FlightFrameWord I n (fun t => ∑ i ∈ s, A i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (FlightFrameWord.zero (I := I) n)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QG.Scalar.Fields
