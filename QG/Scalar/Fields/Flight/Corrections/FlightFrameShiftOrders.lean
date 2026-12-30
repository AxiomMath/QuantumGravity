import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionSum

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

private theorem delay_one (h : FlightFrameExpansion I d A U 0) :
    FlightFrameExpansion I (d+1) (fun t l => ((l : ℂ)⁻¹)^2 • A t l)
      (fun j => Nat.casesOn j 0 U) 0 := by
  let V : Coefficients := fun j => Nat.casesOn j 0 U
  change FlightFrameExpansion I (d+1) (fun t l => ((l : ℂ)⁻¹)^2 • A t l) V 0
  have hWeight (l : ℝ) (hl : 2 ≤ l) : ‖((l : ℂ)⁻¹)^2‖ ≤ 1 := by
    have hOne : 1 ≤ l := by linarith
    have hNonneg : 0 ≤ l := by linarith
    rw [norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNonneg]
    exact pow_le_one₀ (inv_nonneg.mpr hNonneg) (inv_le_one_of_one_le₀ hOne)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [ite_self]
    cases j with
    | zero => exact FlightFrameDegree.zero
    | succ j =>
      rw [show d + 1 - (Nat.succ j : ℝ) = d - j by push_cast; ring]
      simpa only [ite_self] using h.degree j
  · intro K hK hKI
    obtain ⟨r, C, hC, hBound⟩ := h.moderate K hK hKI
    refine ⟨r, C, hC, fun t ht l hl => ?_⟩
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWeight l hl)).trans (hBound t ht l hl)
  · intro K hK hKI n
    cases n with
    | zero =>
      refine ((h.price K hK hKI 0).scale hWeight).trans (.of_eq ?_)
      intro t _ l _
      simp [flightFramePolynomial]
    | succ n =>
      have hShift : FlightFrameApproximation K (2*(n+1))
          (fun t l => ((l : ℂ)⁻¹)^2 • A t l)
          (fun t l => ((l : ℂ)⁻¹)^2 • flightFramePolynomial U n t l) :=
        (show 2*n + 2*1 = 2*(n+1) by omega) ▸ (h.price K hK hKI n).shift 1
      refine hShift.trans (.of_eq ?_)
      intro t _ l _
      rw [flight_frame_polynomial_tail, show V 0 = 0 from rfl, Pi.zero_apply,
        flight_frame_window_zero, zero_add]

theorem FlightFrameExpansion.delay (h : FlightFrameExpansion I d A U 0) (m : ℕ) :
    ∃ V : Coefficients, FlightFrameExpansion I (d+m)
      (fun t l => ((l:ℂ)⁻¹)^(2*m) • A t l) V 0 ∧
      (∀ j < m, V j = 0) ∧ ∀ j, V (j+m) = U j := by
  induction m with
  | zero =>
    refine ⟨U, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun _ => rfl⟩
    simpa only [Nat.cast_zero, add_zero, Nat.mul_zero, pow_zero, one_smul] using h
  | succ m ih =>
    obtain ⟨V, hV, hLow, hHigh⟩ := ih
    let next : Coefficients := fun j => Nat.casesOn j 0 V
    have hNext := delay_one hV
    rw [show d + (m : ℝ) + 1 = d + (Nat.succ m : ℝ) by push_cast; ring] at hNext
    refine ⟨next, hNext.congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl), ?_, ?_⟩
    · intro t _ l _
      rw [smul_smul, ← pow_add, show 2 + 2*m = 2*Nat.succ m by omega]
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => exact hLow j (Nat.lt_of_succ_lt_succ hj)
    · intro j
      exact hHigh j

theorem FlightFrameExpansion.peel (h : FlightFrameExpansion I d A U a) (hI : IsOpen I)
    (m : ℕ) (hA : ∀ K : Set E, IsCompact K → K ⊆ I → FlightFrameApproximation K (2*m) A 0) :
    FlightFrameExpansion I (d-m) (fun t l => (l:ℂ)^(2*m) • A t l) (fun j => U (j+m))
      (if m = 0 then a else 0) := by
  induction m generalizing d A U a with
  | zero =>
    simpa only [Nat.cast_zero, sub_zero, Nat.mul_zero, pow_zero, one_smul,
      Nat.add_zero, ite_true] using h
  | succ m ih =>
    have hCancel := h.cancel hI fun K hK hKI => (hA K hK hKI).mono (by omega)
    have hUp (K : Set E) (hK : IsCompact K) (hKI : K ⊆ I) :
        FlightFrameApproximation K (2*m) (fun t l => (l : ℂ)^2 • A t l) 0 := by
      refine (hA K hK hKI).up.trans (.of_eq ?_)
      intro _ _ l _
      exact smul_zero (A := Op) ((l : ℂ)^2)
    have hPeel := ih hCancel hUp
    rw [show d - 1 - (m : ℝ) = d - (Nat.succ m : ℝ) by push_cast; ring, ite_self] at hPeel
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    refine hPeel.congr ?_ ?_ (fun _ _ => rfl)
    · intro t _ l _
      rw [smul_smul, ← pow_add, show 2*m + 2 = 2*Nat.succ m by omega]
    · intro j t _ x k _
      rw [show j + Nat.succ m = j + m + 1 by omega]

end QG.Scalar.Fields
