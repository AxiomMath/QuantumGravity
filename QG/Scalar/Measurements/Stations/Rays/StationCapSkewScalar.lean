import QG.Scalar.Measurements.Stations.Rays.StationCapSkew
import QG.Scalar.Measurements.Stations.Waves.StationWaveWronskian
import QG.Scalar.Measurements.Stations.Waves.StationWaveBall

/-! The scalar Wronskian on the full cap and its reduction when the test vanishes at the rim. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative
open private stationWaveBall_mem from QG.Scalar.Measurements.Stations.Waves.StationWaveBall

set_option autoImplicit false

theorem StationWaveField.capRegular {d : ℝ} (hd : 0 < d) {V A : ℝ × ℝ → ℝ}
    (hA : StationWaveField d 0 0 V A (fun _ r => A (d-r,r)))
    (r : ℝ) (hs : r ∈ Icc 0 d) : ContDiffAt ℝ 1 (fun z => A (d-z,z)) r := by
  let cap (r : ℝ) : ℝ × ℝ := (d-r,r)
  have hCap : ContDiff ℝ 1 cap := (contDiff_const.sub contDiff_id).prodMk contDiff_id
  refine ContDiffAt.comp r ?_ hCap.contDiffAt
  rcases hs.1.eq_or_lt with hZero | hPos
  · simpa only [cap, ← hZero, sub_zero, stationWaveTime_zero] using
      (hA.axis d ⟨hd.le, le_rfl⟩ 0 le_rfl).1
  · have hMem : cap r ∈ seedMasterGraphTriangle 1 d :=
      ⟨hs, sub_nonneg.mpr hs.2, by simp [cap]⟩
    obtain ⟨ht, htx⟩ := stationWaveBall_mem hMem
    exact (hA.regular (cap r) ht htx hPos).of_le (by norm_num)

/-- Transport the initial-cut Wronskian to the affine parameter of the full cap. -/
theorem stationCapSkew_scalar {d B : ℝ} {X : ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (h : StationWaveCone 0 d B X u v) (hd : 0 < d)
    {V T Y : ℝ × ℝ → ℝ}
    (hT : StationWaveField d 0 0 V T (fun _ r => T (d-r,r)))
    (hY : StationWaveField d 0 0 V Y (fun _ r => Y (d-r,r)))
    {G W : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo 0 B, T (d-X s,X s) = G s)
    (hw : ∀ s ∈ Ioo 0 B, Y (d-X s,X s) = W s) :
    (∫ r in (0:ℝ)..d, T (0,r) * stationWaveTime Y 1 (0,r) -
      stationWaveTime T 1 (0,r) * Y (0,r)) =
      stationCapSkew B G W := by
  let m : ModeIndex := ⟨.scalar, 0, 0, by simp⟩
  have hV : stationWavePotential id 0 V m = V := by
    funext p
    simp [stationWavePotential, angular, m]
  let cap (r : ℝ) : ℝ × ℝ := (d-r,r)
  have hY' : StationWaveField d 0 0 (stationWavePotential id 0 V m) Y (fun _ r => Y (cap r)) :=
    hV.symm ▸ hY
  have hT' : StationWaveField d 0 0 (stationWavePotential id 0 V m) T (fun _ r => T (cap r)) :=
    hV.symm ▸ hT
  calc
    _ = ∫ r in (0:ℝ)..d, Y (cap r) * deriv (fun z => T (cap z)) r -
        deriv (fun z => Y (cap z)) r * T (cap r) := by
      simpa only [sub_zero] using stationWaveWronskian (s := 0) ⟨le_rfl, hd⟩ hY' hT'
    _ = stationCapSkew d (fun r => T (cap r)) (fun r => Y (cap r)) := by
      unfold stationCapSkew
      exact intervalIntegral.integral_congr fun r _ => by ring
    _ = _ := stationCapSkew_affine h hd (hT.capRegular hd) (hY.capRegular hd) hg hw

end QG.Scalar.Measurements.Stations
