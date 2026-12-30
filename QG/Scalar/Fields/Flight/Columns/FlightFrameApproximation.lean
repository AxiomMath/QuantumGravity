import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

/-! Applied errors in the order dictated by the test. The number of
moments required of the input is finite and fixed before the scale,
the central momentum and the seed. -/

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

variable {E : Type*} {K : Set E} {A B D : E → ℝ → Op} {m : ℕ}

def FlightFrameApproximation (K : Set E) (m : ℕ) (A B : E → ℝ → Op) : Prop :=
  ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
    ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : FourierLp} {R : ℝ},
    FlightFrameMoment l p N u R →
      ‖A t l u - B t l u‖ ≤ C*R*(l⁻¹)^m

namespace FlightFrameApproximation

theorem of_op {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ‖A t l - B t l‖ ≤ C*(l⁻¹)^m) :
    FlightFrameApproximation K m A B := by
  refine ⟨0,C,hC,?_⟩
  intro t ht l hl p _ _ u R hu
  have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
  have hle := (A t l - B t l).le_of_opNorm_le (h t ht l hl) u
  rw [mul_right_comm C]
  exact hle.trans (mul_le_mul_of_nonneg_left hu.norm (by positivity))

theorem of_eq (he : ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → A t l = B t l) :
    FlightFrameApproximation K m A B := by
  refine of_op le_rfl fun t ht l hl => ?_
  rw [he t ht l hl,sub_self,norm_zero,zero_mul]

theorem refl (K : Set E) (m : ℕ) (A : E → ℝ → Op) : FlightFrameApproximation K m A A :=
  of_eq fun _ _ _ _ => rfl

theorem trans (h : FlightFrameApproximation K m A B) (g : FlightFrameApproximation K m B D) :
    FlightFrameApproximation K m A D := by
  obtain ⟨N,C,hC,hA⟩ := h
  obtain ⟨M,F,hF,hB⟩ := g
  refine ⟨max N M,C+F,add_nonneg hC hF,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (B t l u) _).trans
    (add_le_add (hA t ht hl p hp hp' (hu.lower (le_max_left ..)))
      (hB t ht hl p hp hp' (hu.lower (le_max_right ..))))

theorem add {A' B' : E → ℝ → Op}
    (h : FlightFrameApproximation K m A B) (g : FlightFrameApproximation K m A' B') :
    FlightFrameApproximation K m (fun t l => A t l + A' t l) (fun t l => B t l + B' t l) := by
  obtain ⟨N,C,hC,hA⟩ := h
  obtain ⟨M,F,hF,hB⟩ := g
  refine ⟨max N M,C+F,add_nonneg hC hF,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [add_apply,add_apply,add_sub_add_comm,add_mul,add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (hA t ht hl p hp hp' (hu.lower (le_max_left ..)))
      (hB t ht hl p hp hp' (hu.lower (le_max_right ..))))

theorem scale (h : FlightFrameApproximation K m A B)
    {d : ℝ → ℂ} (hd : ∀ l, 2 ≤ l → ‖d l‖ ≤ 1) :
    FlightFrameApproximation K m (fun t l => d l • A t l) (fun t l => d l • B t l) := by
  obtain ⟨N,C,hC,hA⟩ := h
  refine ⟨N,C,hC,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [smul_apply,smul_apply,← smul_sub,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hd l hl)).trans (hA t ht hl p hp hp' hu)

theorem post (h : FlightFrameApproximation K m A B)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ t ∈ K, ∀ l, 2 ≤ l → ‖D t l‖ ≤ C) :
    FlightFrameApproximation K m (fun t l => D t l ∘L A t l) (fun t l => D t l ∘L B t l) := by
  obtain ⟨N,F,hF,hA⟩ := h
  refine ⟨N,C*F,mul_nonneg hC hF,?_⟩
  intro t ht l hl p hp hp' u R hu
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← map_sub,
    mul_assoc C,mul_assoc C]
  exact ((D t l).le_of_opNorm_le (hD t ht l hl) _).trans
    (mul_le_mul_of_nonneg_left (hA t ht hl p hp hp' hu) hC)

end FlightFrameApproximation

end QG.Scalar.Fields
