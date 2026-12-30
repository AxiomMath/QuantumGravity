import QG.Canonical.FirstOrder
import QG.Geometry.Constraints.ConnectionRotation
import QG.Geometry.Constraints.VectorRotation
import QG.Geometry.Constraints.RotationAlgebra

/-! Spatial covariance of the summed shift density under unit-scale similarities. -/

noncomputable section

open Matrix QG.ScalarModel QG.Geometry QG.Canonical
open scoped Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationSpherical_shift (T : SpatialSimilarity) (hT : T.length = 1)
    (c : Constants) (z : Fields) (p : Potentials) (v : Vector3)
    (hh : MatSmooth 1 (z.metric c p)) (hφ : Differentiable ℝ z.phi)
    (hY : ∀ i, Differentiable ℝ (p.Y i)) (hv : ∀ i, Differentiable ℝ (v i))
    (x : Space3) :
    (∑ i, Energy.shift c (T.data z) (T.potentials p) i (T.vector v i) x) =
      ∑ i, Energy.shift c z p i (v i) (T.point x) := by
  let q := T.point x
  let h := z.metric c p
  let P := z.momentum c p
  let g (i : Axis) := partialD z.phi i q
  let G (i k l : Axis) := entryD h i k l q
  let A (i : Axis) := ∑ k, ∑ l, P q k l * G i k l
  let D : Mat3 := Matrix.of fun i k => partialD (v i) k q
  have hInv : T.length⁻¹ = 1 := by rw [hT,inv_one]
  have hMetric := T.data_metric z c p
  have hMomentum : (T.data z).momentum c (T.potentials p) = T.metric P := by
    rw [T.data_momentum z c p hY,hInv,one_smul]
  have hPi : (T.data z).pi x = z.pi q := by
    change T.length⁻¹ * z.pi q = _
    rw [hInv,one_mul]
  have hGrad (i : Axis) : partialD (T.data z).phi i x = T.vec g i := by
    change partialD (z.phi ∘ T.point) i x = _
    rw [T.partial_pull (hφ q) i,hInv,one_mul]
  have hContract (i : Axis) :
      (∑ k, ∑ l, (T.data z).momentum c (T.potentials p) x k l *
        entryD ((T.data z).metric c (T.potentials p)) i k l x) = T.vec A i := by
    rw [hMetric,hMomentum]
    calc
      _ = ∑ k, ∑ l, T.conn G i k l * T.mat (P q) k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [T.entry_metric hh x i k l,hInv,one_mul,mul_comm]
        rfl
      _ = T.vec A i := by
        simpa only [A,G,mul_comm] using T.conn_contract G (P q) i
  have hDiff (i k : Axis) : partialD (T.vector v i) k x = T.mat D i k := by
    have he := congrArg (fun M : Mat3 => M i k) (T.vector_diff hv x)
    simpa only [hInv,one_smul,Matrix.of_apply] using he
  have hMomVec (i k : Axis) :
      momentumVector ((T.data z).metric c (T.potentials p)) ((T.data z).momentum c (T.potentials p))
        i k x = T.mat (h q * P q) i k := by
    rw [hMetric,hMomentum]
    change (T.mat (h q) * T.mat (P q)) i k = _
    rw [T.mat_mul]
  simp only [Energy.shift,Finset.sum_add_distrib,← Finset.mul_sum,hPi,hGrad,hContract,hDiff,hMomVec]
  change dotProduct (T.vec (fun i => v i q)) (z.pi q • T.vec g + T.vec A) +
      2 * dot3 (T.mat D) (T.mat (h q * P q)) =
    dotProduct (fun i => v i q) (z.pi q • g + A) + 2 * dot3 D (h q * P q)
  rw [← T.vec_smul,← T.vec_add,T.vec_dot,T.mat_dot]

end QG.Scalar.Measurements.Stations
