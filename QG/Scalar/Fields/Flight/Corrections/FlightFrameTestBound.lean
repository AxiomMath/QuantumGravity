import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximationProduct

/-! Uniform prices for a physical column evaluated on the finitely
many incoming slots. The moment order precedes the packet size. -/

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

variable {E : Type*} {K : Set E}

local notation "Slots" => Component → FourierLp
local notation "Wave" => E → ℝ → (Slots) → FourierLp

variable {X Y : E → ℝ → (Slots) → FourierLp} {m n : ℕ}

def FlightFrameTestBound (K : Set E) (n : ℕ) (X : Wave) : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      ‖X t l u‖ ≤ C * L * (l⁻¹)^n

namespace FlightFrameTestBound

theorem congr (h : FlightFrameTestBound K n X)
    (he : ∀ t ∈ K, ∀ l, 2 ≤ l → ∀ u, Y t l u = X t l u) :
    FlightFrameTestBound K n Y := by
  obtain ⟨N,C,hC,h⟩ := h
  exact ⟨N,C,hC,fun t ht l hl p hp hP u L hL hu =>
    (congrArg norm (he t ht l hl u)).trans_le (h t ht hl p hp hP hL hu)⟩

theorem add (h : FlightFrameTestBound K n X) (g : FlightFrameTestBound K n Y) :
    FlightFrameTestBound K n (fun t l u => X t l u + Y t l u) := by
  obtain ⟨N,C,hC,h⟩ := h
  obtain ⟨M,D,hD,g⟩ := g
  refine ⟨max N M,C+D,add_nonneg hC hD,?_⟩
  intro t ht l hl p hp hP u L hL hu
  rw [add_mul,add_mul]
  exact (norm_add_le ..).trans (add_le_add
    (h t ht hl p hp hP hL fun i => (hu i).lower (le_max_left ..))
    (g t ht hl p hp hP hL fun i => (hu i).lower (le_max_right ..)))

theorem collect {ι : Type*} [Fintype ι] {Z : ι → Wave} {r : ι → ℕ}
    (h : ∀ i, FlightFrameTestBound K (r i) (Z i)) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) → ∀ i,
      ‖Z i t l u‖ ≤ C * L * (l⁻¹)^(r i) := by
  choose N C hC h using h
  refine ⟨Finset.univ.sup N,∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro t ht l hl p hp hP u L hL hu i
  have hl₀ : 0 ≤ l := by linarith
  have hn := Finset.le_sup (f := N) (Finset.mem_univ i)
  have hc := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i)
  exact (h i t ht hl p hp hP hL fun j => (hu j).lower hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hL) (by positivity))

theorem sum {ι : Type*} [Fintype ι] {Z : ι → Wave}
    (h : ∀ i, FlightFrameTestBound K n (Z i)) :
    FlightFrameTestBound K n (fun t l u => ∑ i, Z i t l u) := by
  obtain ⟨N,C,hC,h⟩ := collect (r := fun _ => n) h
  refine ⟨N,Fintype.card ι * C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro t ht l hl p hp hP u L hL hu
  refine (norm_sum_le_of_le _ (fun i _ => h t ht hl p hp hP hL hu i)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end FlightFrameTestBound

end QG.Scalar.Fields
