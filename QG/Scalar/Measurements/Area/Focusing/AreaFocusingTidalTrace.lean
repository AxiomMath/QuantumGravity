import QG.Scalar.Measurements.Area.Focusing.AreaFocusingAffineJacobi

/-! The contraction of the tidal operator in the affine Jacobi equation. -/

noncomputable section

open Matrix QG.ScalarModel

namespace QG.Scalar.Laboratory

/-- Coordinate matrix of the linear map (j \mapsto R(k,j)k). -/
def affineTidalMatrix (g : Metric4) (p k : Four) : Tensor :=
  Matrix.of fun a l => ∑ b, ∑ i, riemann g p a b i l * at4 k b * at4 k i

theorem affineTidalMatrix_mulVec (g : Metric4) (p k j : Four) (a : Index) :
    (affineTidalMatrix g p k *ᵥ at4 j) a = affineTidalEntry g p k j a := by
  simp only [affineTidalMatrix, affineTidalEntry, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The affine Jacobi curvature has negative Ricci trace in this curvature convention. -/
theorem affineTidalMatrix_trace (g : Metric4) (p k : Four) :
    (affineTidalMatrix g p k).trace = -metricPair (ricci g p) k k := by
  have hAnti (a b i j : Index) : riemann g p a b i j = -riemann g p a b j i := by
    simp only [riemann]
    have hSum : (∑ l, (connection g p a i l * connection g p l j b -
        connection g p a j l * connection g p l i b)) =
        ∑ l, -(connection g p a j l * connection g p l i b -
          connection g p a i l * connection g p l j b) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hSum, Finset.sum_neg_distrib]
    ring
  simp only [affineTidalMatrix, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
    metricPair, ricci, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [hAnti a b i a]
  ring

end QG.Scalar.Laboratory
