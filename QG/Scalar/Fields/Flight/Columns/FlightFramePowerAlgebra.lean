import QG.Scalar.Fields.Flight.Columns.FlightFrameBandAdjoint
import QG.Scalar.Fields.Flight.Columns.FlightFrameRestoreRead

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
open QG.Scalar.Geometry.Dirichlet

open private cut_momentum_flip cut_momentum_absorb from QG.Scalar.Fields.Flight.Columns.FlightFrameBandAdjoint

private theorem star_of_pairing (A B : Op)
    (h : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ) : star A = B := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact h u v

private theorem cut_momentum_star {a : Space3 → ℂ} {l M : ℝ}
    (ha : Measurable (flightFrameCutMultiplier a l))
    (hM : ∀ k, ‖flightFrameCutMultiplier a l k‖ ≤ M)
    (hReal : ∀ k, conj (a k) = a k) :
    star (flightFrameMomentumOp (flightFrameCutMultiplier a l)) =
      flightFrameMomentumOp (flightFrameCutMultiplier a l) := by
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hSymbol : (fun k => conj (flightFrameCutMultiplier a l k)) = flightFrameCutMultiplier a l := by
    funext k
    change conj (S.indicator (fun z => a ((l^2)⁻¹ • z)) k) =
      S.indicator (fun z => a ((l^2)⁻¹ • z)) k
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, hReal]
    · rw [indicator_of_notMem hk, map_zero]
  apply star_of_pairing
  intro u v
  have h := flight_frame_momentum_adjoint ha hM u v
  rw [hSymbol] at h
  exact h

private theorem cut_momentum_product {a b : Space3 → ℂ} {l M N : ℝ} (hl : 2 ≤ l)
    (ha : Measurable (flightFrameCutMultiplier a l))
    (hb : Measurable (flightFrameCutMultiplier b l))
    (hM : ∀ k, ‖flightFrameCutMultiplier a l k‖ ≤ M)
    (hN : ∀ k, ‖flightFrameCutMultiplier b l k‖ ≤ N)
    (hProduct : ∀ k : Space3, 1 ≤ ‖k‖ → ‖k‖ ≤ l^4 →
      a ((l^2)⁻¹ • k) * b ((l^2)⁻¹ • k) = 1) :
    flightFrameMomentumOp (flightFrameCutMultiplier a l) *
      flightFrameMomentumOp (flightFrameCutMultiplier b l) = flightFrameBandCut l := by
  let A := flightFrameMomentumOp (flightFrameCutMultiplier a l)
  let B := flightFrameMomentumOp (flightFrameCutMultiplier b l)
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(flight_frame_momentum_op ha hM).2 (B u),
    (flight_frame_momentum_op hb hN).2 u, flight_frame_band_cut hl u] with k hA hB hC
  change A (B u) k = flightFrameCutMultiplier a l k * B u k at hA
  change B u k = flightFrameCutMultiplier b l k * u k at hB
  change flightFrameBandCut l u k = S.indicator (⇑u) k at hC
  change A (B u) k = flightFrameBandCut l u k
  rw [hA, hB, hC]
  change S.indicator (fun z => a ((l^2)⁻¹ • z)) k *
    (S.indicator (fun z => b ((l^2)⁻¹ • z)) k * u k) = S.indicator (⇑u) k
  by_cases hk : k ∈ S
  · simp only [indicator_of_mem hk, ← mul_assoc, hProduct k hk.1 hk.2, one_mul]
  · simp only [indicator_of_notMem hk, zero_mul]

theorem flight_frame_power_algebra {l : ℝ} (hl : 2 ≤ l) :
    let C := flightFrameBandCut l
    let P := flightFrameP l
    let Q := flightFrameQ l
    star C = C ∧ star P = P ∧ star Q = Q ∧
    flightFrameFlip P = P ∧ flightFrameFlip Q = Q ∧
    P * Q = C ∧ Q * P = C ∧ C * P = P ∧ C * Q = Q ∧
    ∀ i, star (flightFrameBandD l i) = -flightFrameBandD l i := by
  intro C P Q
  let a (k : Space3) : ℂ := Real.sqrt ‖k‖
  let b (k : Space3) : ℂ := (a k)⁻¹
  obtain ⟨ha, haHom, hb, hbHom⟩ := flight_frame_half_power
  obtain ⟨_, _, hP⟩ := flight_frame_cut_power ha haHom (by norm_num)
  obtain ⟨_, _, hQ⟩ := flight_frame_cut_power hb hbHom (by norm_num)
  obtain ⟨hPMeas, hPBound, _⟩ := hP l hl
  obtain ⟨hQMeas, hQBound, _⟩ := hQ l hl
  have hAReal (k : Space3) : conj (a k) = a k := Complex.conj_ofReal _
  have hBReal (k : Space3) : conj (b k) = b k := by
    change conj ((a k)⁻¹) = (a k)⁻¹
    rw [map_inv₀, hAReal]
  have hAParity (k : Space3) : conj (a (-k)) = a k := by
    simpa only [a, norm_neg] using hAReal k
  have hBParity (k : Space3) : conj (b (-k)) = b k := by
    change conj ((a (-k))⁻¹) = (a k)⁻¹
    rw [map_inv₀, hAParity]
  have hProduct (k : Space3) (hk : 1 ≤ ‖k‖) :
      a ((l^2)⁻¹ • k) * b ((l^2)⁻¹ • k) = 1 := by
    have hl₀ : 0 < l := lt_of_lt_of_le (by norm_num) hl
    have hScale : (l^2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hl₀.ne')
    have hk₀ : k ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hk)
    have hScaled : 0 < ‖(l^2)⁻¹ • k‖ := norm_pos_iff.mpr (smul_ne_zero hScale hk₀)
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hScaled).ne')
  refine ⟨star_of_pairing C C (flight_frame_band_self hl).1,
    cut_momentum_star hPMeas hPBound hAReal, cut_momentum_star hQMeas hQBound hBReal,
    cut_momentum_flip hPMeas hPBound hAParity, cut_momentum_flip hQMeas hQBound hBParity,
    cut_momentum_product hl hPMeas hQMeas hPBound hQBound (fun k hk _ => hProduct k hk),
    cut_momentum_product hl hQMeas hPMeas hQBound hPBound (fun k hk _ =>
      (mul_comm _ _).trans (hProduct k hk)), ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    exact cut_momentum_absorb hl hPMeas hPBound
  · apply ContinuousLinearMap.ext
    exact cut_momentum_absorb hl hQMeas hQBound
  · intro i
    apply star_of_pairing
    intro u v
    rw [neg_apply]
    exact (flight_frame_band_skew hl i).1 u v

end QG.Scalar.Fields
