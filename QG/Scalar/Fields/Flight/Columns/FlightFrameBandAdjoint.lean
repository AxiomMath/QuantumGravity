import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Fields.Flight.Columns.FlightFrameOpAdjoint
import QG.Scalar.Fields.Flight.Columns.FlightFrameFlip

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

open private axis_multiplier unit_multiplier from QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient

private theorem cut_momentum_flip {a : Space3 → ℂ} {l M : ℝ}
    (ha : Measurable (flightFrameCutMultiplier a l))
    (hM : ∀ k, ‖flightFrameCutMultiplier a l k‖ ≤ M)
    (hParity : ∀ k, conj (a (-k)) = a k) :
    flightFrameFlip (flightFrameMomentumOp (flightFrameCutMultiplier a l)) =
      flightFrameMomentumOp (flightFrameCutMultiplier a l) := by
  let s := flightFrameCutMultiplier a l
  let A := flightFrameMomentumOp s
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  have hSymbol (k : Space3) : conj (s (-k)) = s k := by
    have hNeg : -k ∈ S ↔ k ∈ S := by simp only [S, mem_ofPred_eq, norm_neg]
    change conj (S.indicator (fun z => a ((l^2)⁻¹ • z)) (-k)) =
      S.indicator (fun z => a ((l^2)⁻¹ • z)) k
    by_cases hk : k ∈ S
    · rw [indicator_of_mem (hNeg.mpr hk), indicator_of_mem hk, smul_neg, hParity]
    · rw [indicator_of_notMem (mt hNeg.mp hk), indicator_of_notMem hk, map_zero]
  have hRep := (flight_frame_momentum_op ha hM).2
  let J := flightFrameJ
  have hMeasure := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  apply ContinuousLinearMap.ext
  intro u
  rw [flight_frame_flip_apply]
  apply Lp.ext
  filter_upwards [flight_frame_J.1.1 (A (J u)), hMeasure.ae (hRep (J u)),
    hMeasure.ae (flight_frame_J.1.1 u), hRep u] with k hOuter hA hInner hAu
  change J (A (J u)) k = conj (A (J u) (-k)) at hOuter
  change A (J u) (-k) = s (-k) * J u (-k) at hA
  change J u (-k) = conj (u (-(-k))) at hInner
  change A u k = s k * u k at hAu
  change J (A (J u)) k = A u k
  rw [hOuter, hA, hInner, map_mul, hSymbol, neg_neg, starRingEnd_self_apply, hAu]

private theorem cut_momentum_absorb {a : Space3 → ℂ} {l M : ℝ} (hl : 2 ≤ l)
    (ha : Measurable (flightFrameCutMultiplier a l))
    (hM : ∀ k, ‖flightFrameCutMultiplier a l k‖ ≤ M) (u : FourierLp) :
    flightFrameBandCut l (flightFrameMomentumOp (flightFrameCutMultiplier a l) u) =
      flightFrameMomentumOp (flightFrameCutMultiplier a l) u := by
  let v := flightFrameMomentumOp (flightFrameCutMultiplier a l) u
  let S : Set Space3 := {k | 1 ≤ ‖k‖ ∧ ‖k‖ ≤ l^4}
  apply Lp.ext
  filter_upwards [flight_frame_band_cut hl v, (flight_frame_momentum_op ha hM).2 u] with k hcut hv
  change flightFrameBandCut l v k = S.indicator (⇑v) k at hcut
  change v k = flightFrameCutMultiplier a l k * u k at hv
  change flightFrameBandCut l v k = v k
  rw [hcut]
  by_cases hk : k ∈ S
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk, hv, flightFrameCutMultiplier, indicator_of_notMem hk, zero_mul]

theorem flight_frame_band_self {l : ℝ} (hl : 2 ≤ l) :
    let C := flightFrameBandCut l
    (∀ u v, ⟪C u,v⟫_ℂ = ⟪u,C v⟫_ℂ) ∧
    flightFrameFlip C = C ∧ (∀ u, C (C u) = C u) := by
  intro C
  let a : Space3 → ℂ := fun _ => 1
  let s := flightFrameCutMultiplier a l
  obtain ⟨_, _, h⟩ := flight_frame_cut_power contDiffOn_const unit_multiplier (by norm_num)
  have hMeas : Measurable s := (h l hl).1
  have hBound := (h l hl).2.1
  refine ⟨?_, cut_momentum_flip hMeas hBound (fun _ => map_one _),
    cut_momentum_absorb hl hMeas hBound⟩
  have hConj : (fun k => conj (s k)) = s := by
    funext k
    by_cases hk : k ∈ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4}
    · simp only [s, flightFrameCutMultiplier, indicator_of_mem hk, a, map_one]
    · simp only [s, flightFrameCutMultiplier, indicator_of_notMem hk, map_zero]
  intro u v
  have hAdj := flight_frame_momentum_adjoint hMeas hBound u v
  rw [hConj] at hAdj
  exact hAdj

theorem flight_frame_band_skew {l : ℝ} (hl : 2 ≤ l) (i : Axis) :
    let D := flightFrameBandD l i
    (∀ u v, ⟪D u,v⟫_ℂ = ⟪u,-D v⟫_ℂ) ∧
    flightFrameFlip D = D ∧ (∀ u, flightFrameBandCut l (D u) = D u) := by
  intro D
  let a (k : Space3) : ℂ := (k i : ℂ) * Complex.I
  let s := flightFrameCutMultiplier a l
  obtain ⟨hs, hd⟩ := axis_multiplier i
  obtain ⟨M, _, h⟩ := flight_frame_cut_power hs hd (by norm_num)
  have hMeas : Measurable s := (h l hl).1
  have hBound (k : Space3) : ‖s k‖ ≤ M * l^2 := (h l hl).2.1 k
  have hParity (k : Space3) : conj (a (-k)) = a k := by
    simp only [a, PiLp.neg_apply, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, neg_mul_neg]
  refine ⟨?_, cut_momentum_flip hMeas hBound hParity, cut_momentum_absorb hl hMeas hBound⟩
  have hConj (k : Space3) : conj (s k) = -s k := by
    by_cases hk : k ∈ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4}
    · simp only [s, flightFrameCutMultiplier, indicator_of_mem hk, a, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg]
    · simp only [s, flightFrameCutMultiplier, indicator_of_notMem hk, map_zero, neg_zero]
  intro u v
  have hNeg : flightFrameMomentumOp (fun k => conj (s k)) v = -D v := by
    have hm : Measurable (fun k => conj (s k)) := Complex.continuous_conj.measurable.comp hMeas
    have hb (k : Space3) : ‖conj (s k)‖ ≤ M * l^2 := by
      simpa only [Complex.norm_conj] using hBound k
    apply Lp.ext
    filter_upwards [(flight_frame_momentum_op hm hb).2 v, (flight_frame_momentum_op hMeas hBound).2 v,
      Lp.coeFn_neg (D v)] with k hc hv hn
    change flightFrameMomentumOp (fun z => conj (s z)) v k = conj (s k) * v k at hc
    change D v k = s k * v k at hv
    change (-D v) k = -D v k at hn
    rw [hc, hn, hv, hConj, neg_mul]
  rw [← hNeg]
  exact flight_frame_momentum_adjoint hMeas hBound u v

end QG.Scalar.Fields
