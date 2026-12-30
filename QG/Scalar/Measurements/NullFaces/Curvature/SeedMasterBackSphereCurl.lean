import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

/-! Pointwise spherical divergence of the canonical coexact covector. -/

noncomputable section

open Matrix QG.ScalarModel
open QG.ScalarModel.Null (oddCurl crossMatrix)
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private seedOddCurl_partial seedOddCurl_tangent
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedOddAngular

set_option autoImplicit false
set_option maxHeartbeats 950000

/-- The odd curl is co-closed on the round unit sphere. -/
theorem seedMaster_oddCurl_div {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {n : Space3} (hn : ‖n‖ = 1) :
    flatFaceSphereDiv (fun i x => oddCurl Y x i) n = 0 := by
  rw [flatFaceSphereDiv, seedOddCurl_tangent Y hn, mul_zero, sub_zero]
  simp only [flatFaceSpherePartial, seedOddCurl_partial Y hY]
  have h₁₀ := congrFun (QG.Geometry.partialD_comm hY 1 0) n
  have h₂₀ := congrFun (QG.Geometry.partialD_comm hY 2 0) n
  have h₂₁ := congrFun (QG.Geometry.partialD_comm hY 2 1) n
  norm_num [Fin.sum_univ_three, crossMatrix, axis, PiLp.single_apply,
    Matrix.mul_apply, Matrix.neg_apply, h₁₀, h₂₀, h₂₁]; ring

end QG.Scalar.Laboratory
