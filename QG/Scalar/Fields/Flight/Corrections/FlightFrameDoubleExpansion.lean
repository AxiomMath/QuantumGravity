import QG.Scalar.Fields.Flight.Corrections.FlightFrameDouble
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionFlip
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

theorem flight_frame_double_expansion (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • A i j t) (U i j) 0) :
    ∃ H : (Bool × ι) → (Bool × ι) → Coefficients,
      (∀ i j, FlightFrameExpansion I (-(m:ℝ))
        (fun t l => (l:ℂ)^(2*m) • flightFrameDouble (fun a b => A a b t) i j) (H i j) 0) ∧
      ∀ i j : ι, ∀ t ∈ I, ∀ x k, k ≠ 0 →
        H (false,i) (false,j) 0 t x k = 0 ∧
        H (false,i) (true,j) 0 t x k = U i j 0 t x k := by
  let H (i j : Bool × ι) : Coefficients :=
    if i.1 = j.1 then 0 else
      if i.1 then fun n t x k => conj (U i.2 j.2 n t x (-k)) else U i.2 j.2
  have hZero : FlightFrameExpansion I (-(m : ℝ))
      (fun _ l => (l : ℂ) ^ (2 * m) • (0 : Op)) 0 0 := by
    refine (FlightFrameExpansion.zero hI).congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl)
    intro t ht l hl
    apply ContinuousLinearMap.ext
    intro u
    change (((l : ℂ) ^ (2 * m) • (0 : Op)) u) = (0 : Op) u
    simp only [smul_apply, zero_apply, smul_zero]
  refine ⟨H, ?_, ?_⟩
  · rintro ⟨bi, i⟩ ⟨bj, j⟩
    cases bi <;> cases bj <;>
      simp only [flightFrameDouble, H, Bool.false_eq_true, Bool.true_eq_false,
        ite_true, ite_false]
    · exact hZero
    · exact hA i j
    · refine ((hA i j).flip hI).congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => by simp)
      intro t ht l hl
      rw [flight_frame_flip_scale, map_pow, Complex.conj_ofReal]
    · exact hZero
  · intro i j t ht x k hk
    exact ⟨rfl, rfl⟩

end QG.Scalar.Fields
