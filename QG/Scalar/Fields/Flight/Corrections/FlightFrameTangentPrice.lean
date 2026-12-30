import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSeries
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTrialEquation
import QG.Scalar.Fields.Flight.Corrections.FlightFramePolynomialRows
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlockDuhamel

/-! On a fixed input column the truncated series and its derivative
satisfy the exact block equation up to the first discarded order. -/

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

theorem flight_frame_tangent_price [Fintype ι] [DecidableEq ι] (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I)
    {C : ℝ} (hC : ∀ t ∈ K, ‖flightFrameBlocks (fun i j => A i j t)‖ ≤ C)
    (b : Ix) {U : ℕ → Column} {J : ℕ → (Ix) → ℕ → Path}
    (hU : ∀ n : ℕ, ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (U n i)
      (if n = 0 then (fun _ => if i = b then 1 else 0) else 0))
    (hJ : ∀ n : ℕ, ∀ i, FlightFrameExpansion (I ×ˢ (univ : Set ℝ)) (0-n)
      (fun z l => ∑ j, A i j z.1 ∘L W (U n j z) l) (J n i) 0)
    (hD : ∀ n : ℕ, ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i,
      U n i (t,0) x k = (if n = 0 then (if i = b then 1 else 0) else 0) ∧
      ∀ s : ℝ, HasDerivAt (fun r : ℝ => U n i (t,r) x k)
        (∑ j ∈ Finset.range (n+1), J j i (n-j) (t,s) x k) s)
    (n : ℕ) (a : Ix) :
    FlightFrameApproximation K (2*n)
      (fun t _ => flightFrameBlock (NormedSpace.exp (flightFrameBlocks (fun i j => A i j t))) a b)
      (flightFramePolynomial (fun j t => U j a (t,1)) n) := by
  let V (i : Ix) := flightFramePolynomial (fun j => U j i) n
  let D (i : Ix) := flightFramePolynomial
    (fun r z x k => ∑ j ∈ Finset.range (r+1), J j i (r-j) z x k) n
  apply flight_frame_block_duhamel (V := V) (D := D) (A := fun t i j => A i j t) b (2*n) hC
  · intro i t ht l hl s hs
    exact flight_frame_trial_deriv (fun j => hU j i)
      (fun j t ht x k hk => (hD j t ht x k hk i).2) hI (hKI ht) n l s
  · intro i
    exact flight_frame_trial_initial hI hK hKI
      (fun j t ht x k hk => (hD j t ht x k hk i).1) n
  intro i
  have hSub : K ×ˢ Icc (0:ℝ) 1 ⊆ I ×ˢ (univ : Set ℝ) :=
    fun _ ht => ⟨hKI ht.1,mem_univ _⟩
  have h := flight_frame_polynomial_rows (hI.prod isOpen_univ)
    (fun j => hJ j i) (hK.prod isCompact_Icc) hSub n
  refine (FlightFrameApproximation.of_eq ?_).trans h
  intro t ht l hl
  simp only [V,flightFramePolynomial,ContinuousLinearMap.comp_finsetSum,
    ContinuousLinearMap.comp_smul,Finset.smul_sum]
  exact Finset.sum_comm

end QG.Scalar.Fields
