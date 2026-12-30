import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation
import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftMoment

/-! A product comparison only needs a uniform norm bound on the
outer exact operator. The input to the outer defect is a left row,
so its moments are controlled at the same central momentum. -/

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

variable {E : Type*} {I K : Set E} {A B D : E → ℝ → Op} {m n : ℕ}

theorem FlightFrameLeftForm.bounded [NormedAddCommGroup E] [NormedSpace ℝ E] (h : FlightFrameLeftForm I K A)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l, 2 ≤ l → ‖A t l‖ ≤ C := by
  obtain ⟨C,hC,hA⟩ := h.moment hI hK hKI 0
  refine ⟨C,hC,fun t ht l hl => ContinuousLinearMap.opNorm_le_bound _ hC fun u => ?_⟩
  exact (hA t ht hl (p := 0) (flight_frame_moment_zero_iff.mpr (le_refl ‖u‖))).norm

namespace FlightFrameApproximation

theorem symm (h : FlightFrameApproximation K m A B) :
    FlightFrameApproximation K m B A := by
  obtain ⟨N,C,hC,hA⟩ := h
  exact ⟨N,C,hC,fun t ht l hl p hp hp' u R hu =>
    (norm_sub_rev _ _).trans_le (hA t ht hl p hp hp' hu)⟩

theorem mono (h : FlightFrameApproximation K m A B) (hn : n ≤ m) :
    FlightFrameApproximation K n A B := by
  obtain ⟨N,C,hC,hA⟩ := h
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hp' u R hu
  have h₁ : 1 ≤ l := le_trans (by norm_num) hl
  exact (hA t ht hl p hp hp' hu).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (inv_nonneg.mpr (zero_le_one.trans h₁))
      (inv_le_one_of_one_le₀ h₁) hn) (mul_nonneg hC hu.nonneg))

theorem sum {ι : Type*} (s : Finset ι) {F G : ι → E → ℝ → Op}
    (h : ∀ i ∈ s, FlightFrameApproximation K m (F i) (G i)) :
    FlightFrameApproximation K m (fun t l => ∑ i ∈ s, F i t l)
      (fun t l => ∑ i ∈ s, G i t l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl ..
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem pre [NormedAddCommGroup E] [NormedSpace ℝ E] (h : FlightFrameApproximation K m A B)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (hD : FlightFrameLeftForm I K D) :
    FlightFrameApproximation K m (fun t l => A t l ∘L D t l) (fun t l => B t l ∘L D t l) := by
  obtain ⟨N,C,hC,hA⟩ := h
  obtain ⟨L,hL,h⟩ := hD.moment hI hK hKI N
  refine ⟨N,C*L,mul_nonneg hC hL,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [mul_assoc C L]
  exact hA t ht hl p hp hp' (h t ht hl hu)

theorem product [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ → Op} (h : FlightFrameApproximation K m A B)
    (g : FlightFrameApproximation K m D F) (hI : IsOpen I)
    (hK : IsCompact K) (hKI : K ⊆ I) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ t ∈ K, ∀ l, 2 ≤ l → ‖A t l‖ ≤ C) (hF : FlightFrameLeftForm I K F) :
    FlightFrameApproximation K m (fun t l => A t l ∘L D t l) (fun t l => B t l ∘L F t l) :=
  (g.post hC hA).trans (h.pre hI hK hKI hF)

theorem shift (h : FlightFrameApproximation K m A B) (j : ℕ) :
    FlightFrameApproximation K (m+2*j) (fun t l => ((l:ℂ)⁻¹)^(2*j) • A t l)
      (fun t l => ((l:ℂ)⁻¹)^(2*j) • B t l) := by
  obtain ⟨N,C,hC,hA⟩ := h
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hp' u R hu
  have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
  rw [smul_apply,smul_apply,← smul_sub,norm_smul,norm_pow,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hl₀,pow_add,← mul_assoc,mul_comm _ ((l⁻¹)^(2*j))]
  exact mul_le_mul_of_nonneg_left (hA t ht hl p hp hp' hu) (by positivity)

end FlightFrameApproximation

end QG.Scalar.Fields
