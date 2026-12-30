import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionRow
import QG.Scalar.Fields.Flight.Corrections.FlightFramePull
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSymbol

/-! A column of definite order, followed by one row of the
full generator. Only the diagonal and first variation survive
at the original order. -/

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

variable {A : (Bool × ι) → (Bool × ι) → E → Op}
  {B : (Bool × ι) → (Bool × ι) → ℕ → E → Space3 → Space3 → ℂ}

theorem flight_frame_tangent_row [Fintype ι] (hI : IsOpen I)
    (hA : ∀ i j, FlightFrameExpansion I 0 (fun t _ => A i j t) (B i j) 0)
    (hB : ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ (v : (Ix) → ℂ) i,
      ∑ j, B i j 0 t x k * v j = flightFrameTangentSymbol p q t x v i)
    {U : Column} {a : (Ix) → Space3 → ℂ}
    (hU : ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d (U i) (a i)) (i : Ix) :
    ∃ J : ℕ → Path, FlightFrameExpansion (I ×ˢ (univ : Set ℝ)) d
      (fun z l => ∑ j, A i j z.1 ∘L W (U j z) l) J 0 ∧
      ∀ t ∈ I, ∀ s x k, k ≠ 0 →
        J 0 (t,s) x k = flightFrameTangentSymbol p q t x (fun j => U j (t,s) x k) i := by
  have hP (j : Ix) := (hA i j).pull
    (g := Prod.fst) (J := I ×ˢ (univ : Set ℝ)) contDiff_fst.contDiffOn (fun _ hz => hz.1)
  obtain ⟨J,hJ,h₀⟩ := flight_frame_expansion_row hP hU (hI.prod isOpen_univ)
  refine ⟨J,?_,fun t ht s x k hk => (h₀ (t,s) ⟨ht,mem_univ _⟩ x k hk).trans
    (hB t ht x k hk (fun j => U j (t,s) x k) i)⟩
  rw [show (0 : Space3 → ℂ) = fun _ => 0 from rfl]
  simpa only [zero_add,Pi.zero_apply,zero_mul,Finset.sum_const_zero] using hJ

end QG.Scalar.Fields
