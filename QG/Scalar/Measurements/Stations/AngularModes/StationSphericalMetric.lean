import QG.ScalarModel.Causal
import QG.Geometry.Constraints.StressRotation
import QG.Scalar.Geometry.Radial.Evolution.RadialStationaryRotation

/-! Covariance of the lifted metric as a bilinear form. -/

noncomputable section

open Matrix

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Canonical QG.Scalar.Geometry
open private pureRotation rotation_point from QG.Scalar.Geometry.Radial.Evolution.RadialEquivariance
open private gradient_pair_eq from QG.Geometry.Constraints.StressRotation

set_option autoImplicit false

private theorem assemble_pair_expand (A : Mat3) (N : ℝ) (V : Axis → ℝ) (v w : Four) :
    ScalarModel.metricPair (assemble A N V) v w =
      ((-N ^ 2 + (A *ᵥ V) ⬝ᵥ V) * v.1 * w.1 + v.1 * ((A *ᵥ V) ⬝ᵥ (fun j => w.2 j))) +
      (((fun i => v.2 i) ⬝ᵥ (A *ᵥ V)) * w.1 + (fun i => v.2 i) ⬝ᵥ (A *ᵥ (fun j => w.2 j))) := by
  simp only [ScalarModel.metricPair, Fin.sum_univ_succ (n := 3), assemble, Matrix.of_apply, at4,
    Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
  let B := A *ᵥ V
  change ((-N ^ 2 + B ⬝ᵥ V) * v.1 * w.1 + ∑ j : Axis, B j * v.1 * w.2 j) +
    ((∑ i : Axis, B i * v.2 i * w.1) + ∑ i : Axis, ∑ j : Axis, A i j * v.2 i * w.2 j) = _
  rw [gradient_pair_eq]
  have hRight : (∑ j : Axis, B j * v.1 * w.2 j) = v.1 * (B ⬝ᵥ (fun j => w.2 j)) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hLeft : (∑ i : Axis, B i * v.2 i * w.1) = ((fun i => v.2 i) ⬝ᵥ B) * w.1 := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hRight, hLeft]

theorem stationSpherical_metric (c : Constants) (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {y z : Amp} (h : Energy.data z = (pureRotation U).data (Energy.data y))
    (a : Aux) (r : Space3) (v w : Four) :
    ScalarModel.metricPair (liftMetric c z (rotatedAux U a) (U r))
      (v.1,U v.2) (w.1,U w.2) = ScalarModel.metricPair (liftMetric c y a r) v w := by
  let T := pureRotation U
  let A := spatialMetric c y a r
  let V : Axis → ℝ := fun i => a.2.2 i r
  have hPoint : T.point (U r) = r := (rotation_point U _).trans (U.symm_apply_apply r)
  have hA : spatialMetric c z (rotatedAux U a) (U r) = T.mat A := by
    rw [← Energy.metric_data]
    change (Energy.data z).metric c (T.potentials (Energy.potentials a)) (U r) = T.mat A
    rw [h, T.data_metric]
    change T.mat (spatialMetric c y a (T.point (U r))) = T.mat A
    rw [hPoint]
  have hLapse : (rotatedAux U a).2.1 (U r) = a.2.1 r := by
    change a.2.1 (T.point (U r)) = a.2.1 r
    rw [hPoint]
  have hShift : (fun i => (rotatedAux U a).2.2 i (U r)) = T.vec V := by
    change T.vec (fun i => a.2.2 i (T.point (U r))) = T.vec V
    rw [hPoint]
  have hVec (u : Space3) : (fun i => U u i) = T.vec (fun i => u i) :=
    funext (T.rotation_vec u)
  rw [liftMetric, liftMetric, hA, hLapse, hShift, assemble_pair_expand, assemble_pair_expand]
  simp only [hVec, T.mat_vec, T.vec_dot, A, V]

end QG.Scalar.Measurements.Stations
