import QG.Scalar.Fields.Flight.Columns.FlightFrameApproximation
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain
import QG.Scalar.Fields.Flight.Columns.FlightFrameMultiplierRows

/-! On the signed carriers only the interior symbol matters.
Taking the closure of the quarter ball also handles the inner
endpoint where the cutoff jet is computed by continuity. -/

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

open Metric

theorem flight_frame_multiplier_germ {E : Type*} (K : Set E)
    {a b : Space3 → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hd : HasCompactSupport b)
    (he : ∀ k, ‖k‖ ∈ Ioo (1/4:ℝ) 4 → a k = b k) (m : ℕ) :
    FlightFrameApproximation K m (fun _ l => flightFrameMomentumOp (fun k => a ((l^2)⁻¹ • k)))
      (fun _ l => flightFrameMomentumOp (fun k => b ((l^2)⁻¹ • k))) := by
  obtain ⟨C,hC,hA⟩ := flight_frame_scaled_multiplier ha hc
  obtain ⟨D,hD,hB⟩ := flight_frame_scaled_multiplier hb hd
  refine ⟨m,(C+D)*4^m,by positivity,?_⟩
  intro _ _ l hl p hp hp' u R hu
  have hnear : ball p (1/4) ⊆ {k | a k = b k} := by
    intro k hk
    rw [mem_ball,dist_eq_norm] at hk
    have h₁ := norm_sub_le k (k-p)
    have h₂ := norm_add_le (k-p) p
    rw [sub_sub_cancel] at h₁
    rw [sub_add_cancel] at h₂
    exact he k (by constructor <;> linarith)
  have hclosed := closure_minimal hnear (isClosed_eq ha.continuous hb.continuous)
  rw [closure_ball p (by norm_num : (1/4:ℝ) ≠ 0)] at hclosed
  let s := (l^2)⁻¹
  obtain ⟨hm,hBound,_,hRep⟩ := hA s
  obtain ⟨hn,hBound',_,hRep'⟩ := hB s
  let q := fun k => a (s • k) - b (s • k)
  have hq (k) : ‖q k‖ ≤ C+D := (norm_sub_le _ _).trans (add_le_add (hBound k) (hBound' k))
  have hzero (k) (hk : ‖s • k - p‖ ≤ 1/4) : q k = 0 :=
    sub_eq_zero.mpr (hclosed (mem_closedBall.mpr (by rwa [dist_eq_norm])))
  have hdiff : ⇑(flightFrameMomentumOp (fun k => a (s • k)) u -
      flightFrameMomentumOp (fun k => b (s • k)) u) =ᵐ[volume] fun k => q k * u k := by
    filter_upwards [Lp.coeFn_sub (flightFrameMomentumOp (fun k => a (s • k)) u)
      (flightFrameMomentumOp (fun k => b (s • k)) u),hRep u,hRep' u] with k h h1 h2
    simp only [h,Pi.sub_apply,h1,h2,q,sub_mul]
  have h := (flight_frame_exterior (le_trans (by norm_num : (1:ℝ) ≤ 2) hl)
    p (Lp.stronglyMeasurable u).measurable hu.1 (hm.sub hn) (add_nonneg hC hD) hq hzero).2
  rw [Lp.norm_def,eLpNorm_congr_ae hdiff,toReal_eLpNorm]
  have hl₀ : 0 ≤ l := le_trans (by norm_num) hl
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2
    (by positivity)) (by positivity))

end QG.Scalar.Fields
