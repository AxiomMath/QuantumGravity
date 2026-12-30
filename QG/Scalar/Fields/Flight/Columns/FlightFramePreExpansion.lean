import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionProduct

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

open scoped Topology SchwartzMap

theorem FlightFrameApproximation.pre_expansion {D : E → ℝ → Op} {m : ℕ}
    (h : FlightFrameApproximation K m A B) (hA : FlightFrameModerate K A)
    (hB : FlightFrameModerate K B) (hD : FlightFrameExpansion I d D U a)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) :
    FlightFrameApproximation K m (fun t l => A t l ∘L D t l) (fun t l => B t l ∘L D t l) := by
  obtain ⟨j, hPostA⟩ := hA.post m
  obtain ⟨k, hPostB⟩ := hB.post m
  let n := m + max j k
  have hPrice := hD.price K hK hKI n
  have hLeft := flight_frame_polynomial_left hD.sep hI hKI n
  have hnA : 2 * (m + j) ≤ 2 * n :=
    Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_left j k) m)
  have hnB : 2 * (m + k) ≤ 2 * n :=
    Nat.mul_le_mul_left 2 (Nat.add_le_add_left (le_max_right j k) m)
  have hm : m ≤ 2 * m := by omega
  have hBefore := (hPostA (hPrice.mono hnA)).mono hm
  have hAfter := (hPostB (hPrice.mono hnB)).mono hm
  exact hBefore.trans ((h.pre hI hK hKI hLeft).trans hAfter.symm)

end QG.Scalar.Fields
