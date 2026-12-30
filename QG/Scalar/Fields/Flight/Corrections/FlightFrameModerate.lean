import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximationProduct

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

variable {E : Type*} {K : Set E} {A B D : E → ℝ → Op} {m n : ℕ}

def FlightFrameModerate (K : Set E) (A : E → ℝ → Op) : Prop :=
  ∃ n : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ‖A t l‖ ≤ C*l^(2*n)

private theorem frame_moderate_cancel (l : ℝ) (hl : l ≠ 0) (m j : ℕ) :
    l^(2*j) * (l⁻¹)^(2*(m+j)) = (l⁻¹)^(2*m) := by
  rw [Nat.mul_add, pow_add, mul_left_comm (l^(2*j)) ((l⁻¹)^(2*m)), ← mul_pow, mul_inv_cancel₀ hl, one_pow, mul_one]

theorem FlightFrameModerate.of_bound {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ K, ∀ l : ℝ, 2 ≤ l → ‖A t l‖ ≤ C) : FlightFrameModerate K A := by
  refine ⟨0, C, hC, fun t ht l hl => ?_⟩
  simpa only [Nat.mul_zero, pow_zero, mul_one] using h t ht l hl

theorem FlightFrameModerate.add (h : FlightFrameModerate K A) (g : FlightFrameModerate K B) :
    FlightFrameModerate K (fun t l => A t l + B t l) := by
  obtain ⟨r, C, hC, hA⟩ := h
  obtain ⟨s, L, hL, hB⟩ := g
  refine ⟨max r s, C + L, add_nonneg hC hL, ?_⟩
  intro t ht l hl
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hPow {q : ℕ} (hq : q ≤ max r s) : l^(2*q) ≤ l^(2*max r s) :=
    pow_le_pow_right₀ hl₁ (Nat.mul_le_mul_left 2 hq)
  calc
    ‖A t l + B t l‖ ≤ C*l^(2*r) + L*l^(2*s) :=
      (norm_add_le _ _).trans (add_le_add (hA t ht l hl) (hB t ht l hl))
    _ ≤ C*l^(2*max r s) + L*l^(2*max r s) :=
      add_le_add (mul_le_mul_of_nonneg_left (hPow (le_max_left r s)) hC)
        (mul_le_mul_of_nonneg_left (hPow (le_max_right r s)) hL)
    _ = (C + L)*l^(2*max r s) := (add_mul ..).symm

theorem FlightFrameModerate.compose (h : FlightFrameModerate K A) (g : FlightFrameModerate K B) :
    FlightFrameModerate K (fun t l => A t l ∘L B t l) := by
  obtain ⟨r, C, hC, hA⟩ := h
  obtain ⟨s, L, hL, hB⟩ := g
  refine ⟨r + s, C*L, mul_nonneg hC hL, ?_⟩
  intro t ht l hl
  have hl₀ : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 2).trans hl
  calc
    ‖A t l ∘L B t l‖ ≤ ‖A t l‖ * ‖B t l‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C*l^(2*r)) * (L*l^(2*s)) :=
      mul_le_mul (hA t ht l hl) (hB t ht l hl) (norm_nonneg _)
        (mul_nonneg hC (pow_nonneg hl₀ _))
    _ = (C*L)*l^(2*(r+s)) := by
      rw [Nat.mul_add, pow_add]
      exact mul_mul_mul_comm _ _ _ _

theorem FlightFrameModerate.up (h : FlightFrameModerate K A) :
    FlightFrameModerate K (fun t l => (l:ℂ)^2 • A t l) := by
  obtain ⟨r, C, hC, hA⟩ := h
  refine ⟨r + 1, C, hC, ?_⟩
  intro t ht l hl
  have hl₀ : 0 ≤ l := (by norm_num : (0 : ℝ) ≤ 2).trans hl
  rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl₀]
  calc
    l^2 * ‖A t l‖ ≤ l^2 * (C*l^(2*r)) :=
      mul_le_mul_of_nonneg_left (hA t ht l hl) (sq_nonneg l)
    _ = C*l^(2*(r+1)) := by
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_left_comm, mul_comm (l^2)]

theorem FlightFrameModerate.post (h : FlightFrameModerate K D) (m : ℕ) :
    ∃ j : ℕ, ∀ {A B : E → ℝ → Op}, FlightFrameApproximation K (2*(m+j)) A B →
      FlightFrameApproximation K (2*m) (fun t l => D t l ∘L A t l)
        (fun t l => D t l ∘L B t l) := by
  obtain ⟨j, C, hC, hD⟩ := h
  refine ⟨j, ?_⟩
  intro A B hAB
  obtain ⟨N, F, hF, hErr⟩ := hAB
  refine ⟨N, C*F, mul_nonneg hC hF, ?_⟩
  intro t ht l hl p hp hp' u R hu
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub]
  calc
    _ ≤ (C*l^(2*j)) * ‖A t l u - B t l u‖ := (D t l).le_of_opNorm_le (hD t ht l hl) _
    _ ≤ (C*l^(2*j)) * (F*R*(l⁻¹)^(2*(m+j))) :=
      mul_le_mul_of_nonneg_left (hErr t ht hl p hp hp' hu)
        (mul_nonneg hC (pow_nonneg hl₀.le _))
    _ = (C*F)*R*(l⁻¹)^(2*m) := by
      rw [mul_assoc C, mul_left_comm (l^(2*j)) (F*R), frame_moderate_cancel l hl₀.ne' m j]
      simp only [mul_assoc]

theorem FlightFrameApproximation.up (h : FlightFrameApproximation K (2*(m+1)) A B) :
    FlightFrameApproximation K (2*m) (fun t l => (l:ℂ)^2 • A t l)
      (fun t l => (l:ℂ)^2 • B t l) := by
  obtain ⟨N, C, hC, hErr⟩ := h
  refine ⟨N, C, hC, ?_⟩
  intro t ht l hl p hp hp' u R hu
  have hl₀ : 0 < l := (by norm_num : (0 : ℝ) < 2).trans_le hl
  rw [smul_apply, smul_apply, ← smul_sub, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hl₀.le]
  calc
    l^2 * ‖A t l u - B t l u‖ ≤ l^2 * (C*R*(l⁻¹)^(2*(m+1))) :=
      mul_le_mul_of_nonneg_left (hErr t ht hl p hp hp' hu) (sq_nonneg l)
    _ = C*R*(l⁻¹)^(2*m) := by
      rw [mul_left_comm (l^2) (C*R), frame_moderate_cancel l hl₀.ne' m 1]

end QG.Scalar.Fields
