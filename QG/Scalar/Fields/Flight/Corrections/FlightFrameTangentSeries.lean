import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentRows
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentStep

/-! Full expansion of the solution of the two triangular
transport equations. Row j contributes to order n only for
j ≤ n. The diagonal term belongs to the ODE solved at n. -/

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

theorem flight_frame_tangent_series [FiniteDimensional ℝ E] [Fintype ι] (hI : IsOpen I)
    (hp : ∀ i, FlightFrameCoefficient I (p i)) (hq : ∀ i, FlightFrameCoefficient I (q i))
    (hA : ∀ i j, FlightFrameExpansion I 0 (fun t _ => A i j t) (B i j) 0)
    (hB : ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ (v : (Ix) → ℂ) i,
      ∑ j, B i j 0 t x k * v j = flightFrameTangentSymbol p q t x v i)
    (v : (Ix) → ℂ) :
    ∃ (U : ℕ → Column) (J : ℕ → (Ix) → ℕ → Path),
      (∀ n : ℕ, ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (U n i)
        (if n = 0 then (fun _ => v i) else 0)) ∧
      (∀ n : ℕ, ∀ i, FlightFrameExpansion (I ×ˢ (univ : Set ℝ)) (0-n)
        (fun z l => ∑ j, A i j z.1 ∘L W (U n j z) l) (J n i) 0) ∧
      (∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i, U 0 i (t,1) x k = flightFrameTangentEnd p q t x v i) ∧
      ∀ n : ℕ, ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i,
        U n i (t,0) x k = (if n = 0 then v i else 0) ∧
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => U n i (t,r) x k)
          (∑ j ∈ Finset.range (n+1), J j i (n-j) (t,s) x k) s := by
  classical
  let Layer (n : ℕ) := {u : Column // ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n)
    (u i) (if n = 0 then (fun _ => v i) else 0)}
  choose J hJ hJ₀ using fun n (u : Layer n) i =>
    flight_frame_tangent_row hI hA hB u.property i
  let R (n : ℕ) (u : ∀ j, j < n → Layer j) (i : Ix) (z : E × ℝ) (x k : Space3) :=
    ∑ j ∈ Finset.range n, if hj : j < n then J j (u j hj) i (n-j) z x k else 0
  have hR (n : ℕ) (u : ∀ j, j < n → Layer j) (i : Ix) :
      FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (R n u i) 0 := by
    let H (j : ℕ) : Path := if hj : j < n then J j (u j hj) i (n-j) else 0
    have hH (j) (hj : j ∈ Finset.range n) :
        FlightFrameDegree (I ×ˢ (univ : Set ℝ)) (0-n) (H j) 0 := by
      have hl := Finset.mem_range.mp hj
      have hd : (0:ℝ)-n = 0-j-((n-j:ℕ):ℝ) := by rw [Nat.cast_sub hl.le]; ring
      rw [hd,show H j = J j (u j hl) i (n-j) from dite_eq_left hl]
      simpa only [ite_self] using (hJ j (u j hl) i).degree (n-j)
    refine (FlightFrameDegree.sum (Finset.range n) hH).congr ?_ ?_
    · intro z hz x k hk
      exact Finset.sum_congr rfl fun j hj => by simp only [H,dite_eq_left (Finset.mem_range.mp hj)]
    intro k hk
    simp
  have step (n : ℕ) (u : ∀ j, j < n → Layer j) :
      ∃ w : Layer n, ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i,
        w.val i (t,0) x k = (if n = 0 then v i else 0) ∧
        (n = 0 → w.val i (t,1) x k = flightFrameTangentEnd p q t x v i) ∧
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => w.val i (t,r) x k)
          (flightFrameTangentSymbol p q t x (fun j => w.val j (t,s) x k) i + R n u i (t,s) x k) s := by
    have h₀ : n = 0 → R n u = 0 := by
      rintro rfl
      funext i z x k
      simp [R]
    obtain ⟨w,hw,he⟩ := flight_frame_tangent_step hI hp hq v n (hR n u) h₀
    exact ⟨⟨w,hw⟩,he⟩
  choose advance hNext using step
  let U : ∀ n, Layer n := Nat.lt_wfRel.wf.fix advance
  have hEq (n : ℕ) : U n = advance n (fun j _ => U j) := WellFounded.fix_eq ..
  have hU (n : ℕ) := hNext n (fun j _ => U j)
  refine ⟨fun n => (U n).val,fun n => J n (U n),fun n => (U n).property,fun n => hJ n (U n),?_,?_⟩
  · intro t ht x k hk i
    dsimp only
    rw [hEq 0]
    exact (hU 0 t ht x k hk i).2.1 rfl
  intro n t ht x k hk i
  have hs := hU n t ht x k hk i
  rw [← hEq n] at hs
  refine ⟨hs.1,fun s => (hs.2.2 s).congr_deriv ?_⟩
  dsimp only
  rw [Finset.sum_range_succ,Nat.sub_self,hJ₀ n (U n) i t ht s x k hk,add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by simp only [dite_eq_left (Finset.mem_range.mp hj)]

end QG.Scalar.Fields
