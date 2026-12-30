import QG.Scalar.Fields.Flight.Columns.FlightFrameCutGradient
import QG.Scalar.Fields.Flight.Columns.FlightFrameSpatialRead
import QG.Scalar.Fields.Peierls.WaitBoundaryFourier

/-! The uncut weak equation paired in angular variables. Retain
the part of the gradient loads outside the restoration band. -/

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

def flightFrameForce (l : ℝ) (v : FourierLp) (R : Axis → FourierLp) : FourierLp :=
  v - ∑ i, (l:ℂ)^2 • flightFrameBandD l i (R i)

theorem flight_frame_force_pair {l : ℝ} (hl : 2 ≤ l) {u : FourierLp} {g : Axis → FourierLp}
    (hg : ∀ i, ⇑(g i) =ᵐ[volume] derivWeight i u) (v : FourierLp) (R : Axis → FourierLp) :
    ⟪u,v⟫_ℂ + ∑ i, ⟪g i,R i⟫_ℂ =
      ⟪u,flightFrameForce l v R⟫_ℂ +
      ∑ i, ⟪g i,R i - flightFrameBandCut l (R i)⟫_ℂ := by
  have h (i : Axis) : ⟪u,(l:ℂ)^2 • flightFrameBandD l i (R i)⟫_ℂ =
      -⟪g i,flightFrameBandCut l (R i)⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [hg i,flight_frame_band_D hl i (R i)] with k h₁ h₂
    simp only [RCLike.inner_apply',h₁,h₂,derivWeight,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  simp only [flightFrameForce,inner_sub_right,inner_sum,h,Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  ring

theorem flight_frame_force_infra {l : ℝ} (hl : 2 ≤ l) (v : FourierLp) (R : Axis → FourierLp) :
    ∀ᵐ k ∂volume, ‖k‖ < 1 → flightFrameForce l v R k = v k := by
  let D := fun i => (l:ℂ)^2 • flightFrameBandD l i (R i)
  have h (i : Axis) : ∀ᵐ k ∂volume, ‖k‖ < 1 → D i k = 0 := by
    filter_upwards [flight_frame_band_D hl i (R i), flight_frame_band_cut hl (R i)] with k hd hc
    intro hk
    have hn : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4} := fun h => hk.not_ge h.1
    exact hd.trans (by rw [derivWeight,hc,indicator_of_notMem hn,mul_zero])
  filter_upwards [Lp.coeFn_sub v (∑ i, D i), Lp.coeFn_finsetSum Finset.univ D,
    ae_all_iff.mpr h] with k hs ht hi
  intro hk
  change (v - ∑ i, D i) k = v k
  rw [hs,Pi.sub_apply,ht,Finset.sum_apply,Finset.sum_eq_zero (fun i _ => hi i hk),sub_zero]

theorem flight_frame_spatial_sum {ι : Type*} [Fintype ι] (u : ι → PhysicalL2)
    (v : ι → FourierLp) {g : Function3}
    (h : ∀ᵐ x ∂volume, g x = ∑ i, flightFrameSpatialRead (v i) x * u i x) :
    (∫ x, g x) = (∑ i, ⟪angularFourierL2 (u i),v i⟫_ℂ).re := by
  have hi (i : ι) : Integrable (fun x => flightFrameSpatialRead (v i) x * u i x) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [integral_congr_ae h,integral_finsetSum _ (fun i _ => hi i),Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← flight_frame_spatial_pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [Real.inner_apply,mul_comm]

theorem flight_frame_angular_norm (u : PhysicalL2) : ‖angularFourierL2 u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := angularFourierL2_real_inner u u
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq] at h
  change (((‖angularFourierL2 u‖:ℂ)^2).re) = _ at h
  rwa [← Complex.ofReal_pow,Complex.ofReal_re] at h

theorem flight_frame_tail_price {l L B : ℝ} (hB : 0 ≤ B) {u : Axis → PhysicalL2}
    (hu : ∀ i, ‖u i‖ ≤ B) {R : Axis → FourierLp}
    (hL : ∀ i, ‖R i - flightFrameBandCut l (R i)‖ ≤ L) :
    ‖∑ i, ⟪angularFourierL2 (u i),R i - flightFrameBandCut l (R i)⟫_ℂ‖ ≤ 3 * B * L := by
  calc
    _ ≤ ∑ _i : Axis, B * L := by
      refine norm_sum_le_of_le _ fun i _ => (norm_inner_le_norm _ _).trans ?_
      rw [flight_frame_angular_norm]
      exact mul_le_mul (hu i) (hL i) (norm_nonneg _) hB
    _ = _ := by simp [Axis,mul_assoc]

end QG.Scalar.Fields
