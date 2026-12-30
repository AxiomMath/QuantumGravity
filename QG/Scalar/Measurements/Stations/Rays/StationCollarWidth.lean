import QG.Scalar.Measurements.Stations.Rays.StationCapEnergy
import QG.Scalar.Measurements.Stations.Optics.PrescribedSeed

/-! A single outer radius and uniform collar widths over all marked cones. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

open private capEnergy_rates from QG.Scalar.Measurements.Stations.Rays.StationCapEnergy

theorem StationRankBox.collarWidth (R : StationRankBox D B)
    (hClock : ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
        C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ 2) :
    ∃ L ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r, ∀ {H : Amp → FaceAffineL2 (B.D θ).B}
        (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H),
      let d := (C.P.realize hχ C.hz).B
      d ≤ L ∧ d⁻¹ ≤ L ∧ 1 ≤ (L+1)-d ∧ (L+1)-d ≤ L+1 ∧ ((L+1)-d)⁻¹ ≤ L+1 := by
  obtain ⟨N, hN, _, hRates⟩ := capEnergy_rates R B.spans.1
  let L := max 1 (max (N*b) B.B₀⁻¹)
  have hL : 1 ≤ L := le_max_left _ _
  refine ⟨L, hL, ?_⟩
  intro θ hθ H C d
  have hd : 0 < d := C.cone.length
  have hdLower : B.B₀ ≤ d := (B.affine.2 θ (B.covers hθ)).trans_eq C.endpoint
  have hContinuous : ContinuousOn C.X (Icc 0 d) := fun t ht =>
    (C.cone.smooth t ht).continuousAt.continuousWithinAt
  have hDifferentiable : DifferentiableOn ℝ C.X (Ioo 0 d) := fun t ht =>
    (C.cone.smooth t (Ioo_subset_Icc_self ht)).differentiableAt_one.differentiableWithinAt
  obtain ⟨s, hs, hSlope⟩ := exists_deriv_eq_slope C.X hd hContinuous hDifferentiable
  have hRim : C.X d = b := C.cone.rim.trans (sub_zero b)
  have hSlope' : deriv C.X s = b / d := by
    simpa only [C.cone.tip, hRim, sub_zero] using hSlope
  have hRate := ((hRates θ hθ).2 C (hClock θ hθ C) s hs).1
  rw [hSlope'] at hRate
  have hNPos : 0 < N := zero_lt_one.trans_le hN
  have hdBound : d ≤ N*b := calc
    d = N * (N⁻¹ * d) := by rw [← mul_assoc, mul_inv_cancel₀ hNPos.ne', one_mul]
    _ ≤ N * b := mul_le_mul_of_nonneg_left ((le_div_iff₀ hd).mp hRate) hNPos.le
  have hdL : d ≤ L := hdBound.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hdInv : d⁻¹ ≤ L := (inv_anti₀ B.affine.1 hdLower).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hWidth : 1 ≤ (L+1)-d := by linarith
  have hWidthInv : ((L+1)-d)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hWidth
  exact ⟨hdL, hdInv, hWidth, sub_le_self _ hd.le, hWidthInv.trans (by linarith)⟩

end QG.Scalar.Measurements.Stations
