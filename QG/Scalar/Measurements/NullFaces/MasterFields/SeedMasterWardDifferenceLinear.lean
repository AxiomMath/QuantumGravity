import QG.Scalar.Fields.Peierls.WaitEulerVariation

/-! Additivity of the affine Euler derivative under pointwise regularity. -/

noncomputable section

open QG.ScalarModel
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (matrixD)
open private metricSecond connectionNumeratorSecond inverseDerivativeVariation
  connectionDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem d4_add_at {u v : Function4} {p : Four}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (i : Index) :
    d4 (u + v) i p = d4 u i p + d4 v i p := by
  have he : affineScalar u v 1 = u + v := by funext q; simp [affineScalar]
  simpa only [he, one_mul] using
    d4_affine (hu.differentiableAt two_ne_zero) (hv.differentiableAt two_ne_zero) 1 i

private theorem d4_d4_add_at {u v : Function4} {p : Four}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (i j : Index) :
    d4 (d4 (u + v) j) i p = d4 (d4 u j) i p + d4 (d4 v j) i p := by
  have he : affineScalar u v 1 = u + v := by funext q; simp [affineScalar]
  simpa only [he, one_mul] using d4_d4_affine hu hv 1 i j

private theorem raise_add_at (g u v : Tensor) : raise g (u + v) = raise g u + raise g v := by
  simp only [raise, Matrix.mul_add, Matrix.add_mul]

private theorem eulerVariation_add_at (c : Constants) {g : Metric4} {φ : Function4}
    {U V : Source} {p : Four}
    (hu : ∀ i j, ContDiffAt ℝ 2 (fun q => U.1 q i j) p) (hu₂ : ContDiffAt ℝ 2 U.2 p)
    (hv : ∀ i j, ContDiffAt ℝ 2 (fun q => V.1 q i j) p) (hv₂ : ContDiffAt ℝ 2 V.2 p) :
    let H (X : Source) : Tensor × ℝ :=
      (raise (g p) ((-c.gamma⁻¹) • traceAdjust (g p)
        (Matrix.of (metricScalarRicciVariation c.gamma g X.1 φ X.2 p))),
        scalarWaveVariation g X.1 φ X.2 p)
    H (U + V) = H U + H V := by
  intro H
  let u := U.1
  let v := V.1
  have hD (k : Index) : matrixD (u + v) k p = matrixD u k p + matrixD v k p := by
    ext i j
    exact d4_add_at (hu i j) (hv i j) k
  have hDD (k l a b : Index) : metricSecond (u + v) p k l a b =
      metricSecond u p k l a b + metricSecond v p k l a b :=
    d4_d4_add_at (hu a b) (hv a b) k l
  have hN (b i j : Index) : connectionNumerator (u + v) p b i j =
      connectionNumerator u p b i j + connectionNumerator v p b i j := by
    simp only [connectionNumerator, hD, Matrix.add_apply]
    abel
  have hND (k b i j : Index) : connectionNumeratorSecond (u + v) p k b i j =
      connectionNumeratorSecond u p k b i j + connectionNumeratorSecond v p k b i j := by
    simp only [connectionNumeratorSecond, hDD]
    abel
  have hInv (k : Index) : inverseDerivativeVariation g (u + v) p k =
      inverseDerivativeVariation g u p k + inverseDerivativeVariation g v p k := by
    simp only [inverseDerivativeVariation, Pi.add_apply, raise_add_at, hD, neg_add,
      Matrix.add_mul, Matrix.mul_add]
    abel
  have hC (a i j : Index) : connectionVariation g (u + v) p a i j =
      connectionVariation g u p a i j + connectionVariation g v p a i j := by
    simp only [connectionVariation, Pi.add_apply, raise_add_at, hN, neg_add, Matrix.add_apply,
      add_mul, mul_add, Finset.sum_add_distrib, add_div]
    abel
  have hCD (k a i j : Index) : connectionDerivativeVariation g (u + v) p k a i j =
      connectionDerivativeVariation g u p k a i j + connectionDerivativeVariation g v p k a i j := by
    simp only [connectionDerivativeVariation, connectionDerivativeVariationLower, hInv, hN, hND,
      Pi.add_apply, raise_add_at, neg_add, Matrix.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib, add_div]
    abel
  have hRicci (i j : Index) : ricciVariation g (u + v) p i j =
      ricciVariation g u p i j + ricciVariation g v p i j := by
    simp only [ricciVariation, ricciVariationQuadratic, Matrix.of_apply, hC, hCD,
      add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel
  have hT : Matrix.of (metricScalarRicciVariation c.gamma g (u + v) φ (U.2 + V.2) p) =
      Matrix.of (metricScalarRicciVariation c.gamma g u φ U.2 p) +
      Matrix.of (metricScalarRicciVariation c.gamma g v φ V.2 p) := by
    ext i j
    simp only [metricScalarRicciVariation, Matrix.of_apply, Matrix.add_apply, hRicci,
      d4_add_at hu₂ hv₂, add_mul, mul_add]
    abel
  have hTrace (T S : Tensor) : traceAdjust (g p) (T + S) =
      traceAdjust (g p) T + traceAdjust (g p) S := by
    simp only [traceAdjust, contract, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
      add_div, add_smul]
    abel
  apply Prod.ext
  · change raise (g p) ((-c.gamma⁻¹) • traceAdjust (g p)
      (Matrix.of (metricScalarRicciVariation c.gamma g (u + v) φ (U.2 + V.2) p))) = _
    rw [hT, hTrace, smul_add, raise_add_at]
    rfl
  · change scalarWaveVariation g (u + v) φ (U.2 + V.2) p =
      scalarWaveVariation g u φ U.2 p + scalarWaveVariation g v φ V.2 p
    simp only [scalarWaveVariation, box, contractedConnectionVariation, contract, Pi.add_apply,
      raise_add_at, Matrix.add_apply, hC, d4_add_at hu₂ hv₂, d4_d4_add_at hu₂ hv₂,
      add_mul, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel

/-- At a nonsingular symmetric solution, the field-equation derivatives add.
The background and the two variations need only be twice differentiable at the test point. -/
theorem seedMaster_hasDerivAt_fieldEq_add {c : Constants} {g : Metric4} {φ : Function4}
    {U V : Source} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) (hφ : ContDiffAt ℝ 2 φ p)
    (hdet : IsUnit (g p).det) (hgs : (g p).IsSymm) (hsol : fieldEq c g φ p = 0)
    (hu : ∀ i j, ContDiffAt ℝ 2 (fun q => U.1 q i j) p) (hu₂ : ContDiffAt ℝ 2 U.2 p)
    (hv : ∀ i j, ContDiffAt ℝ 2 (fun q => V.1 q i j) p) (hv₂ : ContDiffAt ℝ 2 V.2 p)
    {A B : Tensor × ℝ}
    (hA : HasDerivAt (fun s : ℝ => fieldEq c (g + s • U.1) (φ + s • U.2) p) A 0)
    (hB : HasDerivAt (fun s : ℝ => fieldEq c (g + s • V.1) (φ + s • V.2) p) B 0) :
    HasDerivAt (fun s : ℝ => fieldEq c (g + s • (U + V).1) (φ + s • (U + V).2) p)
      (A + B) 0 := by
  have hU := hasDerivAt_fieldEq_at_solution hg hu hφ hu₂ hdet hgs hsol
  have hV := hasDerivAt_fieldEq_at_solution hg hv hφ hv₂ hdet hgs hsol
  have hm (i j : Index) : ContDiffAt ℝ 2 (fun q => (U + V).1 q i j) p :=
    (hu i j).add (hv i j)
  have hs : ContDiffAt ℝ 2 (U + V).2 p := hu₂.add hv₂
  have hSum := hasDerivAt_fieldEq_at_solution hg hm hφ hs hdet hgs hsol
  have h := eulerVariation_add_at c (U := U) (V := V) (g := g) (φ := φ) hu hu₂ hv hv₂
  dsimp only at hU hV hSum h
  rw [h, hU.unique hA, hV.unique hB] at hSum
  exact hSum

end QG.Scalar.Measurements.Stations
