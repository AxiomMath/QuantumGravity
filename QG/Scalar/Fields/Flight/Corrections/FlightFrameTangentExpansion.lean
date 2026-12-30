import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentPrice
import QG.Scalar.Fields.Flight.Corrections.FlightFrameUniformBlocks

/-! The exact ordered logarithm has a homogeneous expansion,
including its tangent. The zeroth coefficient is the ordinary
scalar exponential times the triangular tangent factor. -/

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

theorem flight_frame_tangent_expansion [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
    (hI : IsOpen I)
    (hp : ∀ i, FlightFrameCoefficient I (p i)) (hq : ∀ i, FlightFrameCoefficient I (q i))
    (hA : ∀ i j, FlightFrameExpansion I 0 (fun t _ => A i j t) (B i j) 0)
    (hB : ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ (v : (Ix) → ℂ) i,
      ∑ j, B i j 0 t x k * v j = flightFrameTangentSymbol p q t x v i)
    (a b : Ix) :
    ∃ H : ℕ → E → Symbol, FlightFrameExpansion I 0
      (fun t _ => flightFrameBlock (NormedSpace.exp (flightFrameBlocks (fun i j => A i j t))) a b)
      H (fun _ => if a = b then 1 else 0) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 →
        H 0 t x k = flightFrameTangentEnd p q t x (fun i => if i = b then 1 else 0) a := by
  obtain ⟨U,J,hU,hJ,he,hD⟩ := flight_frame_tangent_series hI hp hq hA hB
    (fun i => if i = b then 1 else 0)
  have bound (K : Set E) (hK : IsCompact K) (hKI : K ⊆ I) :=
    flight_frame_uniform_blocks (L := fun t i j => A i j t) hA hK hKI
  refine ⟨fun n t => U n a (t,1),⟨?_,?_,?_⟩,fun t ht x k hk => he t ht x k hk a⟩
  · intro n
    exact (hU n a).pull (g := fun t => (t,1))
      (contDiffOn_id.prodMk contDiffOn_const) (fun _ ht => ⟨ht,mem_univ _⟩)
  · intro K hK hKI
    obtain ⟨C,_,hC⟩ := bound K hK hKI
    exact flight_frame_exp_moderate hC a b
  intro K hK hKI n
  obtain ⟨C,_,hC⟩ := bound K hK hKI
  exact flight_frame_tangent_price hI hK hKI hC b hU hJ hD n a

end QG.Scalar.Fields
