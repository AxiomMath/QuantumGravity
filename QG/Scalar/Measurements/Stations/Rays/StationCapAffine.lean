import QG.Scalar.Measurements.Stations.Rays.StationCapSkew

/-! The scalar cap pairing in the affine radius. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The affine Wronskian reduces to a single differentiated factor for a zero-rim test. -/
theorem stationCapSkew_end {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) {T Y : ℝ → ℝ}
    (hT : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 T r)
    (hY : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 Y r)
    (ht : T 0 = 0) (hr : T d = 0)
    {G W : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 B, T (X s) = G s)
    (hw : ∀ s ∈ Ioo 0 B, Y (X s) = W s) :
    stationCapSkew B G W = -2 * ∫ s in (0:ℝ)..B, G s * deriv W s := by
  have hMap : MapsTo X (Icc 0 B) (Icc 0 d) := by simpa only [sub_zero] using h.maps
  apply stationCapSkew_parts h.length
    (g := T ∘ X) (w := Y ∘ X)
    (fun s hs => (hT _ (hMap hs)).comp s (h.smooth s hs))
    (fun s hs => (hY _ (hMap hs)).comp s (h.smooth s hs)) _ _ hg hw
  · simp only [Function.comp_apply,h.tip,ht]
  · simp only [Function.comp_apply,h.rim,sub_zero,hr]

/-- The vanishing test trace removes the cap endpoints before transport. -/
theorem stationCapAffine {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d) {T Y : ℝ → ℝ}
    (hT : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 T r)
    (hY : ∀ r ∈ Icc 0 d, ContDiffAt ℝ 1 Y r)
    (ht : T 0 = 0) (hr : T d = 0)
    {G W : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 B, T (X s) = G s)
    (hw : ∀ s ∈ Ioo 0 B, Y (X s) = W s) :
    (∫ r in (0:ℝ)..d, -(T r * deriv Y r - deriv T r * Y r)) =
      -2 * ∫ s in (0:ℝ)..B, G s * deriv W s := by
  exact (stationCapSkew_affine h hd hT hY hg hw).trans
    (stationCapSkew_end h hT hY ht hr hg hw)

end QG.Scalar.Measurements.Stations
