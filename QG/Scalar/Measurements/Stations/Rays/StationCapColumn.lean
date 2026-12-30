import QG.Scalar.Measurements.Stations.Rays.StationCapAffine
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphFlux

/-! The vector cap pairing in the affine radius. -/

noncomputable section

open Matrix MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Componentwise integration by parts with the tip and rim of the test fixed. -/
theorem stationCapSkew_column_end {ι : Type} [Fintype ι] {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) {T Y : ℝ × ℝ → ι → ℝ}
    (hT : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 T p)
    (hY : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 Y p)
    (ht : T (d,0) = 0) (hr : T (0,d) = 0)
    {G W : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Ioo 0 B, T (d-X s,X s) i = G i s)
    (hw : ∀ i, ∀ s ∈ Ioo 0 B, Y (d-X s,X s) i = W i s) :
    (∑ i, stationCapSkew B (G i) (W i)) =
      -2 * ∑ i, ∫ s in (0:ℝ)..B, G i s * deriv (W i) s := by
  let cap (r : ℝ) : ℝ × ℝ := (d-r,r)
  let trace (F : ℝ × ℝ → ι → ℝ) (i : ι) (r : ℝ) := F (cap r) i
  have hCap : ContDiff ℝ 1 cap := (contDiff_const.sub contDiff_id).prodMk contDiff_id
  have hCapMem (r : ℝ) (hs : r ∈ Icc 0 d) : cap r ∈ seedMasterGraphTriangle 1 d :=
    ⟨hs, sub_nonneg.mpr hs.2, by simp [cap]⟩
  have hTrace {F : ℝ × ℝ → ι → ℝ}
      (hF : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 F p)
      (i : ι) (r : ℝ) (hs : r ∈ Icc 0 d) : ContDiffAt ℝ 1 (trace F i) r :=
    contDiffAt_pi.mp ((hF (cap r) (hCapMem r hs)).comp r hCap.contDiffAt) i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact stationCapSkew_end h (hTrace hT i) (hTrace hY i)
    (by simp [trace, cap, ht]) (by simp [trace, cap, hr]) (hg i) (hw i)

/-- Transport the cap pairing by applying the scalar identity to each component. -/
theorem stationCapColumn {ι : Type} [Fintype ι] {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d) {T Y : ℝ × ℝ → ι → ℝ}
    (hT : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 T p)
    (hY : ∀ p ∈ seedMasterGraphTriangle 1 d, ContDiffAt ℝ 1 Y p)
    (ht : T (d,0) = 0) (hr : T (0,d) = 0)
    {G W : ι → ℝ → ℝ}
    (hg : ∀ i, ∀ s ∈ Ioo 0 B, T (d-X s,X s) i = G i s)
    (hw : ∀ i, ∀ s ∈ Ioo 0 B, Y (d-X s,X s) i = W i s) :
    (∫ r in (0:ℝ)..d, -(T (d-r,r) ⬝ᵥ fderiv ℝ Y (d-r,r) (-1,1) -
      fderiv ℝ T (d-r,r) (-1,1) ⬝ᵥ Y (d-r,r))) =
      -2 * ∑ i, ∫ s in (0:ℝ)..B, G i s * deriv (W i) s := by
  exact (stationCapSkew_column h hd hT hY hg hw).trans
    (stationCapSkew_column_end h hT hY ht hr hg hw)

end QG.Scalar.Measurements.Stations
