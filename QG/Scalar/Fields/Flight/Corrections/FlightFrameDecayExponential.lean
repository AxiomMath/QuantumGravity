import QG.Scalar.Fields.Flight.Corrections.FlightFrameDecaySquare
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameBlockExpDefect
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion

/-! A negative order correction has an exact exponential.
Its difference from the identity has the same order and the
same principal matrix as the correction itself. -/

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

variable [Fintype ι] [DecidableEq ι] {m : ℕ}

theorem flight_frame_decay_exponential [FiniteDimensional ℝ E] (hI : IsOpen I)
    (hm : 1 ≤ m) (hA : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • A i j t) (B i j) 0) (a b : Ix) :
    let D := if a = b then ContinuousLinearMap.id ℂ FourierLp else 0
    let P := fun t => flightFrameBlock (NormedSpace.exp (flightFrameBlocks
      (fun i j => A i j t))) a b
    ∃ H : ℕ → E → Symbol, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • (P t - D)) H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = B a b 0 t x k := by
  intro D P
  have hUnscaled (i j : Ix) : ∃ V : ℕ → E → Symbol,
      FlightFrameExpansion I 0 (fun t _ => A i j t) V 0 ∧ V 0 = 0 := by
    obtain ⟨V,hV,h₀,_⟩ := (hA i j).delay m
    rw [neg_add_cancel] at hV
    refine ⟨V,hV.congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl),h₀ 0 hm⟩
    intro t _ l hl
    have hNe : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [smul_smul,← mul_pow,inv_mul_cancel₀ hNe,one_pow,one_smul]
  choose V hV h₀ using hUnscaled
  have hTop (t) (_ : t ∈ I) (x k) (_ : k ≠ 0) (v : (Ix) → ℂ) (i : Ix) :
      ∑ j, V i j 0 t x k * v j = flightFrameTangentSymbol 0 0 t x v i := by
    simp [h₀,flightFrameTangentSymbol]
  obtain ⟨X,hX,_⟩ := flight_frame_tangent_expansion (A := A) (B := V) (p := 0) (q := 0)
    hI (fun _ => .zero) (fun _ => .zero) hV hTop a b
  have hId : ∃ Y : ℕ → E → Symbol, FlightFrameExpansion I 0 (fun _ _ => D)
      Y (fun _ => if a = b then 1 else 0) := by
    by_cases he : a = b
    · simp only [D,he,ite_true]
      exact ⟨_,flight_frame_identity_expansion hI⟩
    simp only [D,he,ite_false]
    exact ⟨0,FlightFrameExpansion.zero hI⟩
  obtain ⟨Y,hY⟩ := hId
  have hSub : FlightFrameExpansion I 0 (fun t _ => P t - D)
      (fun n t x k => X n t x k + -1 * Y n t x k) 0 := by
    refine (hX.add (hY.scale hI (-1)) hI).congr ?_ (fun _ _ _ _ _ _ => rfl) ?_
    · intro t _ l _
      have hD : (-1:ℂ) • D = -D := neg_one_smul ℂ D
      rw [hD,sub_eq_add_neg]
    intro k _
    by_cases he : a = b <;> simp [he]
  have hClose (K : Set E) (hK : IsCompact K) (hKI : K ⊆ I) :
      FlightFrameApproximation K (2*(m+1)) (fun t _ => P t - D) (fun t _ => A a b t) := by
    obtain ⟨_,_,hBound⟩ := flight_frame_uniform_blocks (L := fun t i j => A i j t) hV hK hKI
    have h := flight_frame_block_exp_defect hBound
      (flight_frame_decay_square (A := A) hI hm hA hK hKI) a b
    obtain ⟨N,C,hC,h⟩ := h
    refine ⟨N,C,hC,?_⟩
    intro t ht l hl p hp hp' u R hu
    have hPrice : ‖P t u - (D + A a b t) u‖ ≤ C * R * (l⁻¹)^(2*(m+1)) :=
      h t ht hl p hp hp' hu
    rwa [sub_apply,sub_sub,← add_apply]
  have h := hSub.peel_compare (B := fun t _ => A a b t) (m := m) hI
    (by rw [zero_sub]; exact hA a b) hClose (V := B a b)
  rwa [zero_sub] at h

end QG.Scalar.Fields
