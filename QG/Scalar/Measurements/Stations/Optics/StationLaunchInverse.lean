import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Smooth inverse densities at the physical and the optical launch sites. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel.Null

set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The absolute Jacobian and the inverse only need to be smooth at
points of the chosen compact support. -/
theorem stationLaunchInverse {q : QuotientPoint → QuotientPoint} {U : Set QuotientPoint}
    {a : QuotientPoint} (ha : U ∈ 𝓝 a) (hinj : InjOn q U)
    (hq : ContDiffAt ℝ ∞ q a) (hbij : Function.Bijective (fderiv ℝ q a)) :
    q '' U ∈ 𝓝 (q a) ∧
    ContDiffAt ℝ ∞ (Function.invFunOn q U) (q a) ∧
    ContDiffAt ℝ ∞ (fun b => |(fderiv ℝ q b).det|) a ∧
    0 < |(fderiv ℝ q a).det| := by
  classical
  let L := LinearEquiv.ofBijective (fderiv ℝ q a).toLinearMap hbij
  have hD : HasFDerivAt q (L.toContinuousLinearEquiv : QuotientPoint →L[ℝ] QuotientPoint) a :=
    (hq.differentiableAt (by simp)).hasFDerivAt
  let E := hq.toOpenPartialHomeomorph q hD (by simp)
  have hTar : q a ∈ E.target := hq.image_mem_toOpenPartialHomeomorph_target hD (by simp)
  have hInv : E.symm (q a) = a := hq.localInverse_apply_image hD (by simp)
  have hE : ContDiffAt ℝ ∞ E.symm (q a) := hq.to_localInverse hD (by simp)
  have hLocal : ∀ᶠ y in 𝓝 (q a), E.symm y ∈ U ∧ q (E.symm y) = y := by
    filter_upwards [hE.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (E.symm (q a)) by
      rwa [hInv]), E.open_target.mem_nhds hTar] with y hy ht
    exact ⟨hy,E.right_inv ht⟩
  have hDet : (fderiv ℝ q a).det ≠ 0 := L.isUnit_det'.ne_zero
  refine ⟨hLocal.mono fun y hy => ⟨E.symm y,hy⟩,?_,ContDiffAt.abs ?_ hDet,abs_pos.mpr hDet⟩
  · apply hE.congr_of_eventuallyEq
    filter_upwards [hLocal] with y hy
    exact (congrArg (Function.invFunOn q U) hy.2.symm).trans (hinj.leftInvOn_invFunOn hy.1)
  · let b := Module.finBasis ℝ QuotientPoint
    change ContDiffAt ℝ ∞ (fun p => (fderiv ℝ q p).toLinearMap.det) a
    simp only [← LinearMap.det_toMatrix b,Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp a
      ((hq.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := b i)))

end QG.Scalar.Measurements.Stations
