import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansion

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

theorem FlightFrameDegree.scale (h : FlightFrameDegree I d F a) (z : ℂ) :
    FlightFrameDegree I d (fun t x k => z * F t x k) (fun k => z * a k) := by
  have hg : FlightFrameHomogeneous 0 (fun _ => z) := by
    intro r hr k hk
    rw [Real.rpow_zero,one_smul]
  simpa only [zero_add] using (FlightFrameDegree.momentum contDiffOn_const hg).mul h

theorem FlightFrameExpansion.scale (h : FlightFrameExpansion I d A U a) (hI : IsOpen I)
    (z : ℂ) :
    FlightFrameExpansion I d (fun t l => z • A t l) (fun j t x k => z * U j t x k)
      (fun k => z * a k) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    refine ((h.degree j).scale z).congr (fun _ _ _ _ _ => rfl) ?_
    intro k hk
    by_cases hj : j = 0 <;> simp [hj]
  · intro K hK hKI
    obtain ⟨n,C,hC,hBound⟩ := h.moderate K hK hKI
    refine ⟨n,‖z‖*C,by positivity,?_⟩
    intro t ht l hl
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound t ht l hl) (norm_nonneg z)
  intro K hK hKI n
  obtain ⟨N,C,hC,hErr⟩ := h.price K hK hKI n
  refine ⟨N,‖z‖*C,by positivity,?_⟩
  intro t ht l hl p hp hp' u R hu
  have he : flightFramePolynomial (fun j t x k => z * U j t x k) n t l =
      z • flightFramePolynomial U n t l := by
    unfold flightFramePolynomial
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [(h.sep j).window_scale hI (hKI ht),smul_comm]
  rw [he,smul_apply,smul_apply,← smul_sub,norm_smul,
    mul_assoc ‖z‖,mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (hErr t ht hl p hp hp' hu) (norm_nonneg z)

end QG.Scalar.Fields
