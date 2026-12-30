import QG.Scalar.Measurements.Stations.Waves.StationWaveBase
import QG.Scalar.Measurements.Stations.MarkedRadius

/-! Jacobian bounds for the station coordinate from radius and affine secants. -/

noncomputable section

open Filter Set QG.ScalarModel
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-- Radius derivative bounds and affine secant bounds control the derivative
of the inverse station coordinate at every interior affine point. -/
theorem StationWaveCone.jacobian {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {b K a A : ℝ} {z : Label}
    (D : Canonical.Null.Diamond e b z) {X R : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 b D.B X u v)
    (hb : 0 < b) (hK : 0 < K) (ha : 0 < a) (hA : 0 < A)
    (hSec : ∀ {r s : ℝ}, r ∈ Icc 0 D.rim → s ∈ Icc 0 D.rim → r ≤ s →
      s-r ≤ D.affine s - D.affine r ∧ D.affine s - D.affine r ≤ K*(s-r))
    (h₀ : R 0 = 0) (h₁ : R b = D.rim)
    (hR : ∀ s ∈ Icc 0 b, DifferentiableAt ℝ R s ∧ a ≤ deriv R s ∧ deriv R s ≤ A)
    (hBack : ∀ s ∈ Icc 0 b, X (D.affine (R s)) = s) :
    let J := max (K*A) a⁻¹
    ∀ s ∈ Ioo 0 D.B, J⁻¹ ≤ deriv X s ∧ deriv X s ≤ J := by
  intro J
  have hRC : ContinuousOn R (Icc 0 b) :=
    fun s hs => (hR s hs).1.continuousAt.continuousWithinAt
  have hRD : DifferentiableOn ℝ R (interior (Icc 0 b)) :=
    fun s hs => (hR s (interior_subset hs)).1.differentiableWithinAt
  have hRadius {r t : ℝ} (hr : r ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hrt : r ≤ t) :
      a * (t - r) ≤ R t - R r ∧ R t - R r ≤ A * (t - r) :=
    ⟨(convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv hRC hRD
        (fun s hs => (hR s (interior_subset hs)).2.1) r hr t ht hrt,
      (convex_Icc _ _).image_sub_le_mul_sub_of_deriv_le hRC hRD
        (fun s hs => (hR s (interior_subset hs)).2.2) r hr t ht hrt⟩
  have hMonoR : MonotoneOn R (Icc 0 b) :=
    fun _ hr _ ht hrt =>
      sub_nonneg.mp ((mul_nonneg ha.le (sub_nonneg.mpr hrt)).trans (hRadius hr ht hrt).1)
  have hMapsR : MapsTo R (Icc 0 b) (Icc 0 D.rim) := by
    intro t ht
    exact ⟨h₀.ge.trans (hMonoR (left_mem_Icc.mpr hb.le) ht ht.1),
      (hMonoR ht (right_mem_Icc.mpr hb.le) ht.2).trans h₁.le⟩
  have hMapsX : MapsTo X (Icc 0 D.B) (Icc 0 b) := by
    simpa only [sub_zero] using h.maps
  have hInverse {s : ℝ} (hs : s ∈ Icc 0 D.B) : D.affine (R (X s)) = s := by
    have hr := hMapsR (hMapsX hs)
    have hAffineMem : D.affine (R (X s)) ∈ Icc 0 D.B :=
      faceAffine_image D ▸ mem_image_of_mem D.affine hr
    exact h.coord.injOn hAffineMem hs (hBack (X s) (hMapsX hs))
  have hJ : 0 < J := (mul_pos hK hA).trans_le (le_max_left _ _)
  have hSlope {s t : ℝ} (hs : s ∈ Icc 0 D.B) (ht : t ∈ Icc 0 D.B) (hst : s < t) :
      J⁻¹ ≤ slope X s t ∧ slope X s t ≤ J := by
    have hXt := h.coord.monotoneOn hs ht hst.le
    have hRad := hRadius (hMapsX hs) (hMapsX ht) hXt
    obtain ⟨hAffineLo, hAffineHi⟩ := hSec (hMapsR (hMapsX hs)) (hMapsR (hMapsX ht))
      (hMonoR (hMapsX hs) (hMapsX ht) hXt)
    rw [hInverse hs, hInverse ht] at hAffineLo hAffineHi
    have hLo : t - s ≤ (X t - X s) * J := calc
      _ ≤ K * (R (X t) - R (X s)) := hAffineHi
      _ ≤ K * (A * (X t - X s)) := mul_le_mul_of_nonneg_left hRad.2 hK.le
      _ = (X t - X s) * (K * A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hXt)
    have hDiff := sub_pos.mpr hst
    rw [slope_def_field]
    constructor
    · apply (le_div_iff₀ hDiff).mpr
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hJ).mpr hLo
    · apply (div_le_iff₀ hDiff).mpr
      calc
        _ ≤ a⁻¹ * (t - s) := by
          rw [inv_mul_eq_div]
          exact (le_div_iff₀ ha).mpr (by
            simpa only [mul_comm a (X t - X s)] using hRad.1.trans hAffineLo)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hDiff.le
  intro s hs
  have hLimit : Tendsto (slope X s) (𝓝[>] s) (𝓝 (deriv X s)) :=
    (h.smooth s (Ioo_subset_Icc_self hs)).differentiableAt_one.hasDerivAt.tendsto_slope.mono_left
      (nhdsGT_le_nhdsNE s)
  have hNear : ∀ᶠ t in 𝓝[>] s, J⁻¹ ≤ slope X s t ∧ slope X s t ≤ J := by
    filter_upwards [self_mem_nhdsWithin (a := s) (s := Ioi s),
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)] with t hst ht
    exact hSlope (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst
  exact ⟨ge_of_tendsto hLimit (hNear.mono fun _ ht => ht.1),
    le_of_tendsto hLimit (hNear.mono fun _ ht => ht.2)⟩

end QG.Scalar.Measurements.Stations
