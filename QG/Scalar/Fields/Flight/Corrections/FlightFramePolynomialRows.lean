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

theorem flight_frame_polynomial_rows (hI : IsOpen I) {D : ℕ → Operator}
    {H : ℕ → Coefficients} (hD : ∀ j : ℕ, FlightFrameExpansion I (d-j) (D j) (H j) 0)
    (hK : IsCompact K) (hKI : K ⊆ I) (n : ℕ) :
    FlightFrameApproximation K (2*n)
      (fun t l => ∑ j ∈ Finset.range n, ((l:ℂ)⁻¹)^(2*j) • D j t l)
      (flightFramePolynomial
        (fun r t x k => ∑ j ∈ Finset.range (r+1), H j (r-j) t x k) n) := by
  have hRows (j : ℕ) (hj : j ∈ Finset.range n) : FlightFrameApproximation K (2*n)
      (fun t l => ((l : ℂ)⁻¹)^(2*j) • D j t l)
      (fun t l => ((l : ℂ)⁻¹)^(2*j) • flightFramePolynomial (H j) (n-j) t l) := by
    have hjn := Finset.mem_range.mp hj
    have hOrder : 2*(n-j) + 2*j = 2*n := by omega
    simpa only [hOrder] using ((hD j).price K hK hKI (n-j)).shift j
  refine (FlightFrameApproximation.sum (Finset.range n) hRows).trans (.of_eq ?_)
  intro t ht l hl
  let z : ℂ := (l : ℂ)⁻¹
  let M (j q : ℕ) : Op := W (H j q t) l
  calc
    _ = ∑ a ∈ (Finset.range n).sigma (fun j => Finset.range (n-j)),
          z^(2*(a.1+a.2)) • M a.1 a.2 := by
      simp only [z, M, flightFramePolynomial, Finset.sum_sigma, Finset.smul_sum, smul_smul,
        Nat.mul_add, pow_add]
    _ = ∑ b ∈ (Finset.range n).sigma (fun r => Finset.range (r+1)),
          z^(2*b.1) • M b.2 (b.1-b.2) := by
      refine Finset.sum_nbij' (fun a => ⟨a.1+a.2, a.1⟩) (fun b => ⟨b.2, b.1-b.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨j, q⟩ ha
        simp only [Finset.mem_sigma, Finset.mem_range] at ha ⊢
        omega
      · rintro ⟨r, j⟩ hb
        simp only [Finset.mem_sigma, Finset.mem_range] at hb ⊢
        omega
      · rintro ⟨j, q⟩ _
        simp
      · rintro ⟨r, j⟩ hb
        simp only [Finset.mem_sigma, Finset.mem_range] at hb
        have hr : j + (r - j) = r := by omega
        exact congrArg (fun s : ℕ => (⟨s, j⟩ : Σ _ : ℕ, ℕ)) hr
      · rintro ⟨j, q⟩ _
        simp
    _ = _ := by
      simp only [Finset.sum_sigma, flightFramePolynomial]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.smul_sum]
      have hWindow := flight_frame_window_sum (Finset.range (r+1))
        (fun j _ => (hD j).sep (r-j)) hI (hKI ht) l
      exact congrArg (z^(2*r) • ·) hWindow.symm

end QG.Scalar.Fields
