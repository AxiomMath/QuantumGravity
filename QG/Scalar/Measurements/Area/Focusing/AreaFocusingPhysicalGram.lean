import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalAssembly
import QG.Scalar.Geometry.Spacetime.NormalGaussVariation

/-! Supply the padded Gram and radius identities in the normalization. -/

noncomputable section

open Filter Matrix Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private project_mul_self project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra
open private rayScreen_tangent from QG.Scalar.Measurements.Area.Focusing.AreaFocusingJacobiScreen
open private metricPair_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation

/-- Relate the unnormalized angular Gram to the actual shape. -/
theorem affineScreen_gram_shape {g : Metric4} {U : Rays} (n : Angle) (t : ℝ)
    (hSym : (g (U n.val t)).IsSymm) (hPos : 0 < radiusSq g U t n.val) :
    screenMetric g U t n.val + (1-Project n.val) =
      (Real.sqrt (radiusSq g U t n.val))^2 • (shape g U n.val t * Project n.val) +
        (1-Project n.val) := by
  let P := Project n.val
  let S := screenMetric g U t n.val
  let d := radiusSq g U t n.val
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hP : P * P = P := project_mul_self n.val hn
  have hPt : Pᵀ = P := project_transpose n.val hn
  have hSt : Sᵀ = S := by
    ext i j
    simp only [S, screenMetric, Matrix.of_apply, Matrix.transpose_apply]
    exact metricPair_comm hSym _ _
  have hPS : P * S = S := rayScreen_tangent g U n.val hn t
  have hSP : S * P = S := by
    simpa only [Matrix.transpose_mul, hPt, hSt] using congrArg Matrix.transpose hPS
  have hd : 0 < d := hPos
  change S + (1-P) = (Real.sqrt d)^2 • ((d⁻¹ • S + 1 - P) * P) + (1-P)
  rw [Real.sq_sqrt hd.le, sub_mul, add_mul, Matrix.smul_mul, hSP, one_mul, hP,
    add_sub_cancel_right, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

end QG.Scalar.Laboratory
