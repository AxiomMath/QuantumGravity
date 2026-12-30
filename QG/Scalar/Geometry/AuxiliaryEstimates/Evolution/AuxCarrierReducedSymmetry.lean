import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Tangency of the algebraic reduced equation to symmetric metric jets. -/

noncomputable section
open QG.ScalarModel Matrix

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private reducedMetric_zero_diagonal connectionRate inverseRate connectionRateProduct
  traceRateProduct ricciRateProduct reducedRateProduct metricJet scalarJet from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxReducedCoefficients

/-- A symmetric perturbation has a symmetric reduced inverse. -/
theorem reducedInverse_symm_of_metricEntries (z : ReducedComponent → ℝ)
    (hz : ∀ i j, z (.inl (i,j)) = z (.inl (j,i))) : (reducedInverse z).IsSymm := by
  have hbase : (assemble (1 : Mat3) 1 0).IsSymm := by
    have h : assemble (1 : Mat3) 1 0 = Matrix.diagonal (Fin.cases (-1 : ℝ) (fun _ => 1)) := by
      have hzero : (Matrix.of (fun _ _ => (0 : ℝ)) : Tensor) = 0 := by ext; rfl
      simpa only [reducedMetric, Pi.zero_apply, hzero, add_zero] using reducedMetric_zero_diagonal
    rw [h]
    exact isSymm_diagonal _
  have hpert : (Matrix.of fun i j => z (.inl (i,j))).IsSymm :=
    IsSymm.ext fun i j => hz j i
  have hmetric : (reducedMetric z).IsSymm := hbase.add hpert
  change (reducedMetric z)⁻¹ᵀ = (reducedMetric z)⁻¹
  rw [transpose_nonsing_inv, hmetric.eq]

private theorem connectionRate_swap (B : Tensor) (U : Index → Tensor)
    (hU : ∀ k, (U k).IsSymm) (a i j : Index) :
    connectionRate B U a i j = connectionRate B U a j i := by
  unfold connectionRate
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [(hU b).apply i j]; ring

private theorem trace_connectionRate (B : Tensor) (U : Index → Tensor)
    (hB : B.IsSymm) (i : Index) :
    (∑ a, connectionRate B U a a i) = trace (B * U i) / 2 := by
  unfold connectionRate
  rw [← Finset.sum_div]
  congr 1
  have hSwap : (∑ a, ∑ b, B a b * U a b i) = ∑ a, ∑ b, B a b * U b a i := by
    rw [Finset.sum_comm (f := fun a b => B a b * U b a i)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hB.apply a b]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, hSwap]
  ring

private theorem inverseRate_symm (B : Tensor) (U : Index → Tensor)
    (hB : B.IsSymm) (hU : ∀ k, (U k).IsSymm) (i : Index) : (inverseRate B U i).IsSymm := by
  unfold inverseRate
  apply IsSymm.neg
  change ((B * U i) * B)ᵀ = _
  rw [transpose_mul, transpose_mul, hB.eq, (hU i).eq, mul_assoc]

private theorem trace_connectionRateProduct_swap (B : Tensor) (U : Index → Tensor)
    (hB : B.IsSymm) (hU : ∀ k, (U k).IsSymm) (i j : Index) :
    (∑ a, connectionRateProduct B U U j a a i) = ∑ a, connectionRateProduct B U U i a a j := by
  simp only [connectionRateProduct, trace_connectionRate _ U (inverseRate_symm B U hB hU _)]
  have hTrace : trace (inverseRate B U j * U i) = trace (inverseRate B U i * U j) := by
    simp only [inverseRate, neg_mul, trace_neg, neg_inj]
    have hCycle := trace_mul_comm (B * U j) (B * U i)
    convert hCycle using 1 <;> simp only [mul_assoc]
  rw [hTrace]

private theorem ricciRateProduct_symm (B : Tensor) (U : Index → Tensor)
    (hB : B.IsSymm) (hU : ∀ k, (U k).IsSymm) (i j : Index) :
    ricciRateProduct B U U i j = ricciRateProduct B U U j i := by
  let C := connectionRate B U
  let D := connectionRateProduct B U U
  have hC (a i j : Index) : C a i j = C a j i := connectionRate_swap B U hU a i j
  have hD (k a i j : Index) : D k a i j = D k a j i :=
    connectionRate_swap (inverseRate B U k) U hU a i j
  have hProduct : (∑ a, ∑ k, C a j k * C k a i) = ∑ a, ∑ k, C a i k * C k a j := by
    rw [Finset.sum_comm (f := fun a k => C a i k * C k a j)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by
      rw [hC a j k, hC k a i, mul_comm]
  have hDD : (∑ a, D j a a i) = ∑ a, D i a a j :=
    trace_connectionRateProduct_swap B U hB hU i j
  have hS₁ : (∑ a, D a a j i) = ∑ a, D a a i j :=
    Finset.sum_congr rfl fun a _ => hD a a j i
  have hS₂ : (∑ a, ∑ k, C a a k * C k j i) = ∑ a, ∑ k, C a a k * C k i j :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => congrArg (C a a k * ·) (hC k j i)
  change (∑ a, ((D a a j i - D j a a i) + ∑ k, (C a a k * C k j i - C a j k * C k a i))) -
    (traceRateProduct B U U i j + traceRateProduct B U U j i) / 2 =
    (∑ a, ((D a a i j - D i a a j) + ∑ k, (C a a k * C k i j - C a i k * C k a j))) -
    (traceRateProduct B U U j i + traceRateProduct B U U i j) / 2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hProduct, hDD, hS₁, hS₂]
  ring

/-- At symmetric metric and first-rate inputs the exact quadratic lower
order term of the same reduced equation has symmetric metric outputs. -/
theorem reducedAcceleration_symm_of_metricEntries (c : Constants) (z : ReducedComponent → ℝ)
    (w : ReducedRate → ℝ) (hB : (reducedInverse z).IsSymm)
    (hw : ∀ k i j, w (k,.inl (i,j)) = w (k,.inl (j,i)))
    (m : Axis → Index → ℝ) (i j : Index) :
    reducedAcceleration c z (.inl (i,j)) w m = reducedAcceleration c z (.inl (j,i)) w m := by
  have hU (k : Index) : (metricJet w k).IsSymm := IsSymm.ext fun i j => hw k j i
  simp only [reducedAcceleration, reducedQuadratic_sum, reducedRateProduct, Sum.elim_inl]
  rw [ricciRateProduct_symm (reducedInverse z) (metricJet w) hB hU i j,
    mul_comm (scalarJet w i) (scalarJet w j)]

end QG.Scalar.Geometry.AuxiliaryPrice
