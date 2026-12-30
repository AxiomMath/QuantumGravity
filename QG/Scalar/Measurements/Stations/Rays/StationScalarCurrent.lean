import QG.Scalar.Measurements.Stations.Rays.StationCapSkewScalar
import QG.Scalar.Measurements.Stations.Rays.StationCapAffine

/-! The scalar Green pairing between the initial cut and the affine cap. -/

noncomputable section

open Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

/-- Transport the scalar Green pairing to the affine radius of the full cap. -/
theorem stationScalarCurrent {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d)
    {V T Y : ℝ × ℝ → ℝ}
    (hT : StationWaveField d 0 0 V T (fun _ r => T (d-r,r)))
    (hY : StationWaveField d 0 0 V Y (fun _ r => Y (d-r,r)))
    (hr : T (0,d) = 0)
    {G W : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 B, T (d-X s,X s) = G s)
    (hw : ∀ s ∈ Ioo 0 B, Y (d-X s,X s) = W s) :
    (∫ r in (0:ℝ)..d, T (0,r) * stationWaveTime Y 1 (0,r) -
      stationWaveTime T 1 (0,r) * Y (0,r)) =
      -2 * ∫ s in (0:ℝ)..B, G s * deriv W s := by
  have hTip : T (d-0,0) = 0 := by
    simpa only [sub_zero,stationWaveTime_zero] using (hT.axis d ⟨hd.le,le_rfl⟩ 0 le_rfl).2
  exact (stationCapSkew_scalar h hd hT hY hg hw).trans
    (stationCapSkew_end h (hT.capRegular hd) (hY.capRegular hd) hTip
      (by simpa only [sub_self] using hr) hg hw)

end QG.Scalar.Measurements.Stations
