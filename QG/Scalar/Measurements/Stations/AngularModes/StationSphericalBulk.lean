import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalConnection
import QG.Canonical.FirstOrder
import QG.Geometry.Constraints.StressRotation
import QG.Geometry.Constraints.VectorRotation

/-! Covariance of the pointwise bulk and lapse densities. -/

noncomputable section

open Matrix QG.ScalarModel QG.Geometry QG.Canonical

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

theorem stationSpherical_bulk (T : SpatialSimilarity) (hT : T.length = 1)
    (c : Constants) (z : Fields) (p : Potentials) (n : Function3)
    (hh : MatSmooth 1 (z.metric c p)) (hφ : Differentiable ℝ z.phi)
    (hY : ∀ i, Differentiable ℝ (p.Y i)) (hn : Differentiable ℝ n)
    (x : Space3) :
    Energy.bulk c (T.data z) (T.potentials p) x = Energy.bulk c z p (T.point x) ∧
      Energy.lapse c (T.data z) (T.potentials p) (n ∘ T.point) x =
        Energy.lapse c z p n (T.point x) := by
  have hMomentum :
      (T.data z).momentum c (T.potentials p) x = T.mat (z.momentum c p (T.point x)) := by
    rw [T.data_momentum z c p hY]
    simp only [hT, inv_one, one_smul, SpatialSimilarity.metric]
  have hKinetic : (T.data z).kinetic c (T.potentials p) x = z.kinetic c p (T.point x) := by
    have hPi : (T.data z).pi x = z.pi (T.point x) := by
      simp only [SpatialSimilarity.data, hT, inv_one, one_mul]
    have hPhi : (T.data z).phi = z.phi ∘ T.point := rfl
    have hGradient := T.gradient_pair ((z.metric c p (T.point x))⁻¹)
      (hφ (T.point x)) (hφ (T.point x))
    rw [hT, inv_one, one_pow, one_mul] at hGradient
    simp only [Fields.kinetic, T.data_metric, SpatialSimilarity.metric, hMomentum,
      T.mat_det, ← T.mat_mul, T.mat_dot, T.mat_inv, hPi, hPhi, hGradient]
  have hGamma :
      gamma3 ((T.data z).metric c (T.potentials p)) x =
        T.conn (gamma3 (z.metric c p) (T.point x)) := by
    rw [T.data_metric]
    funext i j k
    rw [T.gamma_metric hh, hT, inv_one, one_mul]
  have hDens : densInv ((T.data z).metric c (T.potentials p)) x =
      T.mat (densInv (z.metric c p) (T.point x)) := by
    rw [T.data_metric]
    simp only [densInv, SpatialSimilarity.metric, T.mat_det, T.mat_inv, T.mat_smul]
  have hConn := stationSpherical_connection T (densInv (z.metric c p) (T.point x))
    (gamma3 (z.metric c p) (T.point x))
  have hBulk : Energy.bulk c (T.data z) (T.potentials p) x = Energy.bulk c z p (T.point x) := by
    simp only [Energy.bulk, hKinetic, hDens, hGamma, hConn.1]
  refine ⟨hBulk, ?_⟩
  have hFlux : (fun i => Energy.flux ((T.data z).metric c (T.potentials p)) i x) =
      T.vec (fun i => Energy.flux (z.metric c p) i (T.point x)) := by
    change connFlux (densInv ((T.data z).metric c (T.potentials p)) x)
      (gamma3 ((T.data z).metric c (T.potentials p)) x) =
      T.vec (connFlux (densInv (z.metric c p) (T.point x)) (gamma3 (z.metric c p) (T.point x)))
    rw [hDens, hGamma, hConn.2]
  have hGradient : (fun i => partialD (n ∘ T.point) i x) =
      T.vec (fun i => partialD n i (T.point x)) := by
    funext i
    rw [T.partial_pull (hn (T.point x)), hT, inv_one, one_mul]
  have hPair : (∑ k, partialD (n ∘ T.point) k x *
      Energy.flux ((T.data z).metric c (T.potentials p)) k x) =
      ∑ k, partialD n k (T.point x) * Energy.flux (z.metric c p) k (T.point x) := by
    change (fun i => partialD (n ∘ T.point) i x) ⬝ᵥ
      (fun i => Energy.flux ((T.data z).metric c (T.potentials p)) i x) =
      (fun i => partialD n i (T.point x)) ⬝ᵥ
        (fun i => Energy.flux (z.metric c p) i (T.point x))
    rw [hGradient, hFlux, T.vec_dot]
  simp only [Energy.lapse, Function.comp_apply, hBulk, hPair]

end QG.Scalar.Measurements.Stations
