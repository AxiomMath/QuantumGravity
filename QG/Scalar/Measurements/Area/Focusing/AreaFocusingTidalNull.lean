import QG.Scalar.Measurements.Area.Focusing.AreaFocusingTidalTrace
import QG.Scalar.Geometry.Spacetime.FrameCurvature
import QG.Scalar.Fields.Reconstruction.CausalNormal

/-! The two null contractions of the affine tidal matrix. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.Scalar.Fields
open scoped ContDiff Topology Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge
open private coordinate_unit from QG.Scalar.Fields.Reconstruction.CausalNormal

/-- The generator contributes zero to the affine tidal operator. -/
theorem affineTidalMatrix_generator (g : Metric4) (p k : Four) :
    affineTidalMatrix g p k *ᵥ at4 k = 0 := by
  ext a
  rw [affineTidalMatrix_mulVec]
  simp only [affineTidalEntry, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro b _
  let f (i l : Index) := riemann g p a b i l * at4 k b * at4 k i * at4 k l
  have h (i l : Index) : f i l = -f l i := by
    simp only [f, ← curvature_apply]
    rw [QG.Scalar.Geometry.ADM.curvature_antisymm (gamma g) i l p]
    simp only [Matrix.neg_apply]
    ring
  have hNeg : (∑ i, ∑ l, f i l) = -(∑ i, ∑ l, f i l) := by
    conv_lhs => rw [Finset.sum_comm]
    calc
      (∑ l, ∑ i, f i l) = ∑ l, ∑ i, -(f l i) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h _ _
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith

/-- The tidal output pairs to zero with the generator. This follows from metric
skew-adjointness of the curvature on the actual metric. -/
theorem affineTidalMatrix_orthogonal {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm) (hInv : ∀ p ∈ O, IsUnit (g p).det)
    {p : Four} (hp : p ∈ O) (hG : ContDiffAt ℝ 2 g p) (k : Four) :
    at4 k ᵥ* (g p * affineTidalMatrix g p k) = 0 := by
  have hComp (i : Index) : matrixD g i =ᶠ[𝓝 p]
      fun x => (gamma g i x)ᵀ * g x + g x * gamma g i x := by
    filter_upwards [hO.mem_nhds hp] with x hx
    have h := gammaAlong_compatible hO (fun p hp => (hSym p hp).eq) hx (hInv x hx) (unit4 i)
    have hUnit (j : Index) : at4 (unit4 i) j = if j = i then 1 else 0 := by
      rw [← coordinate_apply]
      exact coordinate_unit _ _
    simpa [gammaAlong, hUnit, ite_smul] using h
  have hQuad (i l : Index) : at4 k ⬝ᵥ ((g p * curvature (gamma g) i l p) *ᵥ at4 k) = 0 := by
    let R := curvature (gamma g) i l p
    let H := g p * R
    have hSkew := QG.Scalar.Geometry.ADM.curvature_metric_skew hG (hInv p hp) hComp i l
    have hs : Hᵀ = -H := by
      have he : Hᵀ + H = 0 := by simpa only [H, R, Matrix.transpose_mul, (hSym p hp).eq] using hSkew
      exact eq_neg_of_add_eq_zero_left he
    have h := dotProduct_transpose_mulVec H (at4 k) (at4 k)
    rw [hs, Matrix.neg_mulVec, dotProduct_neg] at h
    change at4 k ⬝ᵥ (H *ᵥ at4 k) = 0
    linarith
  ext l
  change (at4 k ᵥ* (g p * affineTidalMatrix g p k)) l = 0
  have hCol : (fun a => affineTidalMatrix g p k a l) =
      ∑ i, at4 k i • (curvature (gamma g) i l p *ᵥ at4 k) := by
    funext a
    simp only [affineTidalMatrix, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, curvature_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hColG : (fun a => (g p * affineTidalMatrix g p k) a l) =
      ∑ i, at4 k i • ((g p * curvature (gamma g) i l p) *ᵥ at4 k) := by
    change g p *ᵥ (fun a => affineTidalMatrix g p k a l) = _
    rw [hCol, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  change (at4 k ⬝ᵥ fun a => (g p * affineTidalMatrix g p k) a l) = 0
  rw [hColG, dotProduct_sum]
  simp only [dotProduct_smul, hQuad, smul_zero, Finset.sum_const_zero]

end QG.Scalar.Laboratory
