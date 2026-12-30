import QG.Scalar.Fields.Peierls.WaitBoundaryContract
import QG.Scalar.Geometry.Spacetime.ADMConnection

/-! The covariant metric variation in a moving frame. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (frameD frameMetric frameConnection frameConnection_change)
open QG.Scalar.Geometry.Gauge (matrixD matrixD_apply gamma)
open private frameD_mul_at frameD_transpose connectionAlong from QG.Scalar.Geometry.Spacetime.FrameCurvature

/-- The induced covariant derivative is the pullback in each metric slot,
with the frame column in the derivative slot. -/
theorem frame_covariantMetricVariation {g b Q : Metric4} {p : Four}
    (hb : ContDiffAt ℝ 1 b p) (hQ : ContDiffAt ℝ 1 Q p)
    (hdet : IsUnit (Q p).det) (i : Index) :
    frameD Q (frameMetric b Q) i p -
      (frameConnection g Q i p)ᵀ * frameMetric b Q p -
      frameMetric b Q p * frameConnection g Q i p =
        (Q p)ᵀ * (∑ k, Q p k i • covariantMetricVariation g b p k) * Q p := by
  have hT : ContDiffAt ℝ 1 (fun q => (Q q)ᵀ) p := by
    apply QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mpr
    intro a j
    exact (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp hQ) j a
  let E := frameD Q Q i p
  let A := connectionAlong g Q i p
  let C := frameConnection g Q i p
  let Qp := Q p
  let B := b p
  let D := frameD Q b i p
  have hConn : Qp * C = E + A * Qp := frameConnection_change hdet i
  have hConnT : Cᵀ * Qpᵀ = Eᵀ + Qpᵀ * Aᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_add] using congrArg Matrix.transpose hConn
  have hProd : frameD Q (frameMetric b Q) i p = (Eᵀ * B + Qpᵀ * D) * Qp + (Qpᵀ * B) * E := by
    unfold frameMetric
    rw [frameD_mul_at (hT.mul hb) hQ, frameD_mul_at hT hb, frameD_transpose]
  have hD : (∑ k, Q p k i • covariantMetricVariation g b p k) =
      D - Aᵀ * B - B * A := by
    simp only [D, A, B, frameD, connectionAlong, covariantMetricVariation, smul_sub,
      Finset.sum_sub_distrib, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [hProd, hD, frameMetric]
  change _ - Cᵀ * (Qpᵀ * B * Qp) - Qpᵀ * B * Qp * C = _
  rw [show Cᵀ * (Qpᵀ * B * Qp) = (Cᵀ * Qpᵀ) * B * Qp by noncomm_ring,
    show Qpᵀ * B * Qp * C = Qpᵀ * B * (Qp * C) by noncomm_ring, hConnT, hConn]
  noncomm_ring

end QG.Scalar.Fields
