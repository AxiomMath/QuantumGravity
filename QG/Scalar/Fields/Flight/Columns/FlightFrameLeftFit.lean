import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftForm
import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation

/-! Approximation by finite left rows at a prescribed order. The
bounded weights include all inverse powers used in the Taylor terms. -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {A B D : E → ℝ → Op} {m : ℕ}

def FlightFrameLeftFit (I K : Set E) (m : ℕ) (A : E → ℝ → Op) : Prop :=
  ∃ B, FlightFrameLeftForm I K B ∧ FlightFrameApproximation K m A B

theorem FlightFrameLeftForm.fit (h : FlightFrameLeftForm I K A) :
    FlightFrameLeftFit I K m A :=
  ⟨A,h,.refl ..⟩

namespace FlightFrameLeftFit

theorem prepend (h : FlightFrameLeftFit I K m B) (g : FlightFrameApproximation K m A B) :
    FlightFrameLeftFit I K m A := by
  obtain ⟨F,hF,hB⟩ := h
  exact ⟨F,hF,g.trans hB⟩

theorem congr (h : FlightFrameLeftFit I K m B) (he : ∀ t ∈ K, ∀ l, 2 ≤ l → A t l = B t l) :
    FlightFrameLeftFit I K m A :=
  h.prepend (.of_eq he)

theorem add (h : FlightFrameLeftFit I K m A) (g : FlightFrameLeftFit I K m B) :
    FlightFrameLeftFit I K m (fun t l => A t l + B t l) := by
  obtain ⟨F,hF,hA⟩ := h
  obtain ⟨G,hG,hB⟩ := g
  exact ⟨_,hF.add hG,hA.add hB⟩

theorem sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ → Op}
    (h : ∀ i ∈ s, FlightFrameLeftFit I K m (F i)) :
    FlightFrameLeftFit I K m (fun t l => ∑ i ∈ s, F i t l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact FlightFrameLeftForm.zero.fit
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem scale (h : FlightFrameLeftFit I K m A) {d : ℝ → ℂ} (hd : ∀ l, 2 ≤ l → ‖d l‖ ≤ 1) :
    FlightFrameLeftFit I K m (fun t l => d l • A t l) := by
  obtain ⟨F,hF,hA⟩ := h
  exact ⟨_,hF.scale hd,hA.scale hd⟩

theorem position (h : FlightFrameLeftFit I K m A) (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) {f : E → Function3}
    (hf : FlightFrameCoefficient I f) :
    FlightFrameLeftFit I K m (fun t l =>
      flightFramePositionOp (fun x => (f t x : ℂ)) ∘L A t l) := by
  obtain ⟨F,hF,hA⟩ := h
  obtain ⟨C,hC,hP⟩ := (FlightFrameAtInfinity.vanishing hf).multiplier hI hK hKI
  exact ⟨_,hF.position hI hK hKI hf,hA.post hC (fun t ht _ _ => (hP t ht).2.2.2)⟩

end FlightFrameLeftFit

end QG.Scalar.Fields
