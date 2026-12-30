import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximationProduct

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

variable {H G₁ : ℕ → E → Symbol} {m n : ℕ}

def flightFramePolynomial (H : Coefficients) (n : ℕ) (t : E) (l : ℝ) : Op :=
  ∑ i ∈ Finset.range n, ((l:ℂ)⁻¹)^(2*i) • W (H i t) l

theorem flight_frame_polynomial_left {c : ℕ → Space3 → ℂ}
    (h : ∀ i, FlightFrameSeparable I (H i) (c i)) (hI : IsOpen I)
    (hKI : K ⊆ I) (n : ℕ) : FlightFrameLeftForm I K (flightFramePolynomial H n) := by
  induction n with
  | zero =>
    exact FlightFrameLeftForm.zero.congr fun t _ l _ => by
      simp only [flightFramePolynomial, Finset.range_zero, Finset.sum_empty]
  | succ i ih =>
    have hTerm := ((h i).leftForm hI hKI).scale
      (d := fun l : ℝ => ((l : ℂ)⁻¹)^(2*i)) (fun l hl => by
        have h₁ : 1 ≤ l := le_trans (by norm_num) hl
        have h₀ := zero_le_one.trans h₁
        rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀]
        exact pow_le_one₀ (inv_nonneg.mpr h₀) (inv_le_one_of_one_le₀ h₁))
    exact (ih.add hTerm).congr fun t _ l _ => by
      simp only [flightFramePolynomial, Finset.sum_range_succ]

theorem flight_frame_polynomial_truncate {c : ℕ → Space3 → ℂ}
    (h : ∀ i, FlightFrameSeparable I (H i) (c i)) (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) (hm : m ≤ n) :
    FlightFrameApproximation K (2*m) (flightFramePolynomial H n) (flightFramePolynomial H m) := by
  induction n, hm using Nat.le_induction with
  | base => exact FlightFrameApproximation.refl ..
  | succ i hmi ih =>
    obtain ⟨C, hC, hBound⟩ := ((h i).leftForm hI hKI).bounded hI hK hKI
    have hBase : FlightFrameApproximation K 0 (fun t l => W (H i t) l) (fun _ _ => 0) :=
      FlightFrameApproximation.of_op hC fun t ht l hl => by
        simpa only [sub_zero, pow_zero, mul_one] using hBound t ht l hl
    have hShift : FlightFrameApproximation K (2*i)
        (fun t l => ((l : ℂ)⁻¹)^(2*i) • W (H i t) l) (fun _ _ => 0) := by
      have hScaled := hBase.shift i
      rw [zero_add] at hScaled
      refine hScaled.trans (FlightFrameApproximation.of_eq fun _ _ l _ => ?_)
      exact smul_zero (A := Op) (((l : ℂ)⁻¹)^(2*i))
    have hSucc : flightFramePolynomial H (i+1) = fun t l =>
        flightFramePolynomial H i t l + ((l : ℂ)⁻¹)^(2*i) • W (H i t) l := by
      funext t l
      exact Finset.sum_range_succ _ _
    rw [hSucc]
    exact (ih.add (hShift.mono (Nat.mul_le_mul_left 2 hmi))).trans
      (FlightFrameApproximation.of_eq fun _ _ _ _ => add_zero _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem flight_frame_polynomial_tail (H : Coefficients) (n : ℕ) (t : E) (l : ℝ) :
    flightFramePolynomial H (n+1) t l = W (H 0 t) l +
      ((l:ℂ)⁻¹)^2 • flightFramePolynomial (fun i => H (i+1)) n t l := by
  unfold flightFramePolynomial
  rw [Finset.sum_range_succ', Finset.smul_sum, add_comm]
  simp only [mul_zero, pow_zero, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.mul_add, mul_one, pow_add, smul_smul, mul_comm]

end QG.Scalar.Fields
