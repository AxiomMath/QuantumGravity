import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionSum
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionProduct

/-! Multiply a fixed row of exact operators into a homogeneous
column. In the logarithmic evolution each successive column
comes from the inhomogeneous equation at the previous order. -/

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

theorem flight_frame_expansion_row {ι : Type*} [Fintype ι]
    {R : ι → E → ℝ → Op} {H : ι → ℕ → E → Symbol}
    {c : ι → Space3 → ℂ} {P : ι → E → Symbol} {p : ι → Space3 → ℂ}
    (hR : ∀ i, FlightFrameExpansion I d (R i) (H i) (c i))
    (hP : ∀ i, FlightFrameDegree I e (P i) (p i)) (hI : IsOpen I) :
    ∃ X : Coefficients,
      FlightFrameExpansion I (d+e) (fun t l => ∑ i, R i t l ∘L W (P i t) l)
        X (fun k => ∑ i, c i k * p i k) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → X 0 t x k = ∑ i, H i 0 t x k * P i t x k := by
  choose Y hY h₀ using fun i => (hR i).compose ((hP i).window hI) hI
  refine ⟨_,FlightFrameExpansion.sum Finset.univ hI (fun i _ => hY i),?_⟩
  intro t ht x k hk
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [flightFrameLeading,ite_true] using h₀ i t ht x k hk

end QG.Scalar.Fields
