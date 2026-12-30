import QG.Scalar.Fields.Flight.Corrections.FlightFrameShiftOrders
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionScale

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem lift_comparison {m : ℕ} (h : FlightFrameApproximation K (2*(m+1)) A B) :
    FlightFrameApproximation K 2 (fun t l => (l : ℂ)^(2*m) • A t l)
      (fun t l => (l : ℂ)^(2*m) • B t l) := by
  induction m generalizing A B with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, one_smul] using h
  | succ m ih =>
    have hLift := ih h.up
    refine (FlightFrameApproximation.of_eq ?_).trans (hLift.trans (.of_eq ?_))
    · intro t _ l _
      rw [smul_smul, ← pow_add, show 2*m + 2 = 2*Nat.succ m by omega]
    · intro t _ l _
      rw [smul_smul, ← pow_add, show 2*m + 2 = 2*Nat.succ m by omega]

theorem FlightFrameExpansion.decay {m : ℕ}
    (h : FlightFrameExpansion I d (fun t l => (l:ℂ)^(2*m) • A t l) U a)
    (hK : IsCompact K) (hKI : K ⊆ I) :
    FlightFrameApproximation K (2*m) A 0 := by
  have hShift := (h.price K hK hKI 0).shift m
  simp only [Nat.mul_zero, Nat.zero_add] at hShift
  refine (FlightFrameApproximation.of_eq ?_).trans (hShift.trans (.of_eq ?_))
  · intro t _ l hl
    have hNonzero : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hNonzero, one_pow, one_smul]
  · intro t _ l _
    change ((l : ℂ)⁻¹)^(2*m) • flightFramePolynomial U 0 t l = (0 : Op)
    rw [flightFramePolynomial, Finset.range_zero, Finset.sum_empty]
    exact smul_zero (A := Op) (((l : ℂ)⁻¹)^(2*m))

theorem FlightFrameExpansion.peel_compare {m : ℕ}
    (h : FlightFrameExpansion I d A U 0) (hI : IsOpen I)
    (hB : FlightFrameExpansion I (d-m) (fun t l => (l:ℂ)^(2*m) • B t l) V 0)
    (hClose : ∀ K : Set E, IsCompact K → K ⊆ I → FlightFrameApproximation K (2*(m+1)) A B) :
    ∃ H : Coefficients, FlightFrameExpansion I (d-m) (fun t l => (l:ℂ)^(2*m) • A t l) H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = V 0 t x k := by
  have hSmall (L : Set E) (hL : IsCompact L) (hLI : L ⊆ I) :
      FlightFrameApproximation L (2*m) A 0 :=
    ((hClose L hL hLI).mono (by omega)).trans (hB.decay hL hLI)
  have hPeel := h.peel hI m hSmall
  rw [ite_self] at hPeel
  refine ⟨fun j => U (j+m), hPeel, ?_⟩
  have hDifference := hPeel.add (hB.scale hI (-1)) hI
  intro t ht x k hk
  have hSub : {t} ⊆ I := singleton_subset_iff.mpr ht
  have hLift := lift_comparison (hClose {t} isCompact_singleton hSub)
  have hError : FlightFrameApproximation {t} 2
      (fun s l => (l : ℂ)^(2*m) • A s l + (-1 : ℂ) • ((l : ℂ)^(2*m) • B s l)) 0 := by
    obtain ⟨N, C, hC, hBound⟩ := hLift
    refine ⟨N, C, hC, ?_⟩
    intro s hs l hl p hp hp' u R hu
    let T : Op := (l : ℂ)^(2*m) • B s l
    have hNeg : (-1 : ℂ) • T = -T := neg_one_smul ℂ T
    change ‖((l : ℂ)^(2*m) • A s l + (-1 : ℂ) • T) u - (0 : Op) u‖ ≤ C * R * (l⁻¹)^2
    rw [zero_apply, sub_zero, hNeg, add_apply, neg_apply, ← sub_eq_add_neg]
    exact hBound s hs hl p hp hp' hu
  have hZero := hDifference.unique_zero hI (by decide : 0 < 2) isCompact_singleton hSub
    hError (mem_singleton t) x k hk
  exact sub_eq_zero.mp (by simpa only [neg_one_mul, sub_eq_add_neg] using hZero)

end QG.Scalar.Fields
