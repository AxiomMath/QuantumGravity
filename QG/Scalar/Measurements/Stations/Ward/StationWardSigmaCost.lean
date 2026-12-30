import QG.Scalar.Measurements.NullFaces.Flux.FaceHalfDensity
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

/-! One-sided energy continuity of the affine symplectic current. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Null QG.Scalar.Laboratory QG.Scalar.Fields
open private facePosition_tendsto from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergySigma

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

theorem stationWardSigmaCost {d : ℝ} (hd : 0 < d) {F G H : Profile}
    (hF : energyDomain true d F) (hG : energyDomain true d G) (hH : energyDomain true d H) :
    |faceSigma d F H - faceSigma d G H| ≤
      2*d * dist (faceEnergy hF) (faceEnergy hG) * ‖faceEnergy hH‖ := by
  let x := facePosition hd hF - facePosition hd hG
  let y := (faceEnergy hF).fst - (faceEnergy hG).fst
  have hx : ‖x‖ ≤ d * dist (faceEnergy hF) (faceEnergy hG) := by
    rw [show ‖x‖ = dist (facePosition hd hF) (facePosition hd hG) from (dist_eq_norm ..).symm]
    exact facePosition_continuity hd hF hG
  have hy : ‖y‖ ≤ dist (faceEnergy hF) (faceEnergy hG) := by
    rw [show ‖y‖ = dist (faceEnergy hF).fst (faceEnergy hG).fst from (dist_eq_norm ..).symm]
    exact WithLp.dist_fst_le _ _
  have eq : faceSigma d F H - faceSigma d G H =
      ⟪y,facePosition hd hH⟫_ℝ - ⟪x,(faceEnergy hH).fst⟫_ℝ := by
    rw [faceSigma_affine hd hF hH,faceSigma_affine hd hG hH]
    unfold x y
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [eq]
  calc
    _ ≤ |⟪y,facePosition hd hH⟫_ℝ| + |⟪x,(faceEnergy hH).fst⟫_ℝ| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le ⟪y,facePosition hd hH⟫_ℝ 0 ⟪x,(faceEnergy hH).fst⟫_ℝ
    _ ≤ dist (faceEnergy hF) (faceEnergy hG) * (d * ‖faceEnergy hH‖) +
          (d * dist (faceEnergy hF) (faceEnergy hG)) * ‖faceEnergy hH‖ :=
      add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hy (facePosition_norm hd hH)
          (norm_nonneg _) dist_nonneg))
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hx (WithLp.norm_fst_le ..)
          (norm_nonneg _) (mul_nonneg hd.le dist_nonneg)))
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
