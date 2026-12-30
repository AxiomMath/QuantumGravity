import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentBlocks
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionScale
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

variable {ι : Type*} {m : ℕ}
  {A : ι → ι → E → Op} {U : ι → ι → ℕ → E → Symbol}

theorem flight_frame_anti_blocks {B : ι → ι → E → Op} {V : ι → ι → Coefficients}
    (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • A i j t) (U i j) 0)
    (hB : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • B i j t) (V i j) 0) :
    ∃ H : (Bool × ι) → (Bool × ι) → Coefficients,
      (∀ i j, FlightFrameExpansion I (-(m:ℝ))
        (fun t l => (l:ℂ)^(2*m) • flightFrameTangentBlocks
          (-(fun a b => A a b t)) (-(fun a b => B a b t)) i j) (H i j) 0) ∧
      ∀ i j, ∀ t ∈ I, ∀ x k, k ≠ 0 →
        H i j 0 t x k =
          if i.1 = j.1 then -U i.2 j.2 0 t x k else
            if i.1 then -V i.2 j.2 0 t x k else 0 := by
  let H (i j : Bool × ι) (n : ℕ) (t : E) (x k : Space3) : ℂ :=
    if i.1 = j.1 then -U i.2 j.2 n t x k else if i.1 then -V i.2 j.2 n t x k else 0
  have hNeg {X : E → Op} {C : Coefficients}
      (hX : FlightFrameExpansion I (-(m : ℝ)) (fun t l => (l : ℂ)^(2*m) • X t) C 0) :
      FlightFrameExpansion I (-(m : ℝ)) (fun t l => (l : ℂ)^(2*m) • (-X t))
        (fun n t x k => -C n t x k) 0 := by
    refine (hX.scale hI (-1)).congr ?_ ?_ ?_
    · intro t _ l _
      exact (smul_neg ((l : ℂ)^(2*m)) (X t)).trans (neg_one_smul ℂ _).symm
    · intro n t _ x k _
      exact (neg_one_mul (C n t x k)).symm
    · intro k _
      simp only [Pi.zero_apply, mul_zero]
  refine ⟨H, ?_, fun _ _ _ _ _ _ _ => rfl⟩
  intro i j
  by_cases hSame : i.1 = j.1
  · simpa only [flightFrameTangentBlocks, hSame, ite_true, Pi.neg_apply, H] using hNeg (hA i.2 j.2)
  · by_cases hLower : i.1
    · simpa only [flightFrameTangentBlocks, H, ite_eq_right hSame, ite_eq_left hLower, Pi.neg_apply]
        using hNeg (hB i.2 j.2)
    · refine (FlightFrameExpansion.zero (d := -(m : ℝ)) hI).congr ?_ ?_ (fun _ _ => rfl)
      · intro t _ l _
        rw [flightFrameTangentBlocks, ite_eq_right hSame, ite_eq_right hLower]
        exact smul_zero (A := Op) ((l : ℂ)^(2*m))
      · intro n t _ x k _
        dsimp only [H, Pi.zero_apply]
        rw [ite_eq_right hSame, ite_eq_right hLower]

end QG.Scalar.Fields
