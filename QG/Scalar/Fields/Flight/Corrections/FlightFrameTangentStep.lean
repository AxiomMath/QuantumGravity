import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentLeading
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentForced

/-! At order zero use the exact affine exponential. At every
strictly lower order the initial condition and flat term vanish. -/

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

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {d : ℝ}

variable {ι : Type*}

local notation "Ix" => Bool × ι
local notation "Path" => E × ℝ → Symbol

variable {p q : ι → E → Function3}

local notation "W" => flightFrameWindowOp
local notation "Column" => (Ix) → Path

theorem flight_frame_tangent_step [FiniteDimensional ℝ E] (hI : IsOpen I)
    (hp : ∀ i, FlightFrameCoefficient I (p i)) (hq : ∀ i, FlightFrameCoefficient I (q i))
    (v : (Ix) → ℂ) (n : ℕ) {R : Column}
    (hR : ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (R i) 0)
    (h₀ : n = 0 → R = 0) :
    ∃ U : Column,
      (∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (U i)
        (if n = 0 then (fun _ => v i) else 0)) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i,
        U i (t,0) x k = (if n = 0 then v i else 0) ∧
        (n = 0 → U i (t,1) x k = flightFrameTangentEnd p q t x v i) ∧
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => U i (t,r) x k)
          (flightFrameTangentSymbol p q t x (fun j => U j (t,s) x k) i + R i (t,s) x k) s := by
  by_cases hn : n = 0
  · obtain ⟨U,hU,h⟩ := flight_frame_tangent_leading hp hq v
    refine ⟨U,fun i => ?_,?_⟩
    · simpa only [hn,Nat.cast_zero,sub_zero,ite_true] using hU i
    intro t ht x k hk i
    obtain ⟨hu,hu',hd⟩ := h t ht x k hk i
    simp only [h₀ hn,Pi.zero_apply,add_zero,ite_eq_left hn]
    exact ⟨hu,fun _ => hu',hd⟩
  obtain ⟨U,hU,h⟩ := flight_frame_tangent_forced hI hp hq hR
  refine ⟨U,fun i => ?_,?_⟩
  · rw [ite_eq_right hn]
    exact hU i
  intro t ht x k hk i
  rw [ite_eq_right hn]
  exact ⟨(h t ht x k hk i).1,fun he => (hn he).elim,(h t ht x k hk i).2⟩

end QG.Scalar.Fields
