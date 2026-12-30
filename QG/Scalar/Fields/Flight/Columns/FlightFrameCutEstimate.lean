import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierGerm
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowAlgebra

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

theorem flight_frame_cut_estimate {E : Type*} (K : Set E)
    {A : ℝ → Space3 → ℂ} {a : Space3 → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ)
    {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ l, 2 ≤ l → Measurable (A l) ∧ (∀ k, ‖A l k‖ ≤ C*l^2) ∧
      ∀ k, ‖(l^2)⁻¹ • k‖ ∈ Icc (1/4:ℝ) 4 → A l k = a ((l^2)⁻¹ • k))
    (m : ℕ) :
    FlightFrameApproximation K m (fun _ l => flightFrameMomentumOp (A l))
      (fun _ => flightFrameWindowOp (fun _ => a)) := by
  obtain ⟨hw, hc⟩ := flight_frame_window_smooth ha
  obtain ⟨D, hD, hMultiplier⟩ := flight_frame_scaled_multiplier hw hc
  obtain ⟨_, _, _, _, hWindowOne, _⟩ := flight_frame_window
  refine ⟨m + 2, (C + D) * 4^(m + 2), by positivity, ?_⟩
  intro t ht l hl p hp hp' u R hu
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  let s := (l^2)⁻¹
  let B (k : Space3) := (flightFrameWindow * a) (s • k)
  let b (k : Space3) := A l k - B k
  obtain ⟨hMeasA, hBoundA, hAgree⟩ := hA l hl
  obtain ⟨hMeasB, hBoundB, _, hRepB⟩ := hMultiplier s
  have hRepA := (flight_frame_momentum_op hMeasA hBoundA).2 u
  have hBound (k : Space3) : ‖b k‖ ≤ (C + D)*l^2 := by
    calc
      ‖b k‖ ≤ C*l^2 + D :=
        (norm_sub_le _ _).trans (add_le_add (hBoundA k) (hBoundB k))
      _ ≤ C*l^2 + D*l^2 :=
        add_le_add le_rfl (le_mul_of_one_le_right hD (one_le_pow₀ hl₁))
      _ = (C + D)*l^2 := (add_mul ..).symm
  have hZero (k : Space3) (hk : ‖s • k - p‖ ≤ 1/4) : b k = 0 := by
    have hLower := norm_sub_le (s • k) (s • k - p)
    have hUpper := norm_add_le (s • k - p) p
    rw [sub_sub_cancel] at hLower
    rw [sub_add_cancel] at hUpper
    have hBand : ‖s • k‖ ∈ Icc (1/4 : ℝ) 4 := by
      constructor <;> linarith only [hLower, hUpper, hp, hp', hk]
    change A l k - flightFrameWindow (s • k) * a (s • k) = 0
    rw [hAgree k hBand, hWindowOne _ hBand, one_mul, sub_self]
  have hDiff : ⇑(flightFrameMomentumOp (A l) u - flightFrameMomentumOp B u) =ᵐ[volume]
      fun k => b k * u k := by
    filter_upwards [Lp.coeFn_sub (flightFrameMomentumOp (A l) u)
      (flightFrameMomentumOp B u), hRepA, hRepB u] with k hSub hLeft hRight
    change flightFrameMomentumOp B u k = B k * u k at hRight
    simp only [hSub, Pi.sub_apply, hLeft, hRight, b, sub_mul]
  have hExterior := (flight_frame_exterior hl₁ p (Lp.stronglyMeasurable u).measurable hu.1
    (hMeasA.sub hMeasB) (mul_nonneg (add_nonneg hC hD) (sq_nonneg l)) hBound hZero).2
  have hWindow : flightFrameWindowOp (fun _ => a) l = flightFrameMomentumOp B :=
    flight_frame_window_momentum ha l
  change ‖flightFrameMomentumOp (A l) u - flightFrameWindowOp (fun _ => a) l u‖ ≤ _
  rw [hWindow, Lp.norm_def, eLpNorm_congr_ae hDiff, toReal_eLpNorm]
  refine hExterior.trans ?_
  calc
    _ ≤ ((C + D)*l^2) * 4^(m + 2) * R * (l⁻¹)^(m + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2 (by positivity)) (by positivity)
    _ = ((C + D)*4^(m + 2)) * R * (l⁻¹)^m := by
      have hCancel : l^2 * (l⁻¹)^(m + 2) = (l⁻¹)^m := by
        rw [pow_add, mul_left_comm (l^2) ((l⁻¹)^m), ← mul_pow, mul_inv_cancel₀ hl₀.ne',
          one_pow, mul_one]
      calc
        _ = ((C + D)*4^(m + 2)) * R * (l^2 * (l⁻¹)^(m + 2)) := by ring
        _ = _ := by rw [hCancel]

end QG.Scalar.Fields
