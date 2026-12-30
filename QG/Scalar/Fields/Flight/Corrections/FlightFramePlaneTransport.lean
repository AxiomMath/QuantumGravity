import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentumMixed
import QG.Scalar.Geometry.Dirichlet.FlatTransverse

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

theorem flight_frame_plane_transport (H : DensityValues) {«λ₀» : ℝ}
    (hH : H.metric = «λ₀» • (1 : Mat3)) (n : Axis → ℝ)
    {P : Mat3} (sym : P.IsSymm) (trace : P.trace = 0)
    (trans : ∀ j, (∑ i, n i * P i j) = 0) :
    (∀ {D : DensityRates} {R : Mat3} {v : Axis → ℝ},
      (∀ k i j, D.metricGrad k i j = n k * R i j) →
      (∀ i j, D.shiftGrad i j = n i * v j) →
      dot3 (metricLieOfRates H D) P = (∑ i, H.shift i * n i) * dot3 R P) ∧
    (∀ u : ℝ, dot3 (u • (1 : Mat3)) P = 0) ∧
    (∀ v : Axis → ℝ, dot3 (Matrix.of fun i j =>
      n i * v j + n j * v i - (2/3) * kr i j * ∑ k, n k * v k) P = 0) := by
  let F (v : Axis → ℝ) : Mat3 := Matrix.of fun i j => n i * v j
  have hF (v : Axis → ℝ) : dot3 (F v) P = 0 := by
    unfold dot3
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      (∑ i, F v i j * P i j) = v j * (∑ i, n i * P i j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [F, Matrix.of_apply]; ring
      _ = 0 := by rw [trans j, mul_zero]
  have hTranspose (v : Axis → ℝ) : dot3 (F v)ᵀ P = dot3 (F v) P := by
    simp only [dot3, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [sym.apply j i]
  have hSymPair (v : Axis → ℝ) : dot3 (F v + (F v)ᵀ) P = 0 := by
    rw [dot3_add_left, hTranspose, hF, add_zero]
  have hTrace (u : ℝ) : dot3 (u • (1 : Mat3)) P = 0 := by
    rw [dot3_scale, dot3_comm (1 : Mat3) P, trace_pair, trace, mul_zero]
  refine ⟨?_, hTrace, ?_⟩
  · intro D R v hGrad hShift
    have hLie : metricLieOfRates H D =
        (∑ k, H.shift k * n k) • R + «λ₀» • (F v + (F v)ᵀ) := by
      ext i j
      simp [metricLieOfRates, hH, hGrad, hShift, F, Matrix.one_apply, Finset.sum_add_distrib,
        ← mul_assoc, ← Finset.sum_mul, mul_ite, ite_mul]
      exact add_assoc _ _ _
    rw [hLie, dot3_add_left, dot3_scale, dot3_scale, hSymPair, mul_zero, add_zero]
  · intro v
    let s := (2/3 : ℝ) * ∑ k, n k * v k
    have hLong : (Matrix.of fun i j => n i * v j + n j * v i -
          (2/3) * kr i j * ∑ k, n k * v k : Mat3) =
        F v + (F v)ᵀ - s • (1 : Mat3) := by
      ext i j
      simp only [F, s, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, kr]
      split <;> ring
    rw [hLong, dot3_sub_left, hSymPair, hTrace, sub_zero]

end QG.Scalar.Fields
