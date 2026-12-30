import QG.Geometry.Constraints.ConnectionRotation
import QG.Geometry.Hamiltonian.CurvatureBulk

/-! The connection bulk contraction and flux under spatial similarities. -/

noncomputable section

open Matrix QG.ScalarModel QG.Geometry

set_option autoImplicit false

namespace QG.Scalar.Measurements.Stations

open private contract_product_first contract_product_second from QG.Geometry.Constraints.ConnectionRotation

theorem stationSpherical_connection (T : SpatialSimilarity) (C : Mat3)
    (G : Axis → Axis → Axis → ℝ) :
    connBulk (T.mat C) (T.conn G) = connBulk C G ∧
      connFlux (T.mat C) (T.conn G) = T.vec (connFlux C G) := by
  constructor
  · let first (D : Axis → Axis → Axis → ℝ) : Mat3 :=
      Matrix.of fun i j => ∑ k, ∑ l, D k k l * D l i j
    let second (D : Axis → Axis → Axis → ℝ) : Mat3 :=
      Matrix.of fun i j => ∑ k, ∑ l, D k j l * D l i k
    have hFirst : first (T.conn G) = T.mat (first G) :=
      Matrix.ext fun i j => contract_product_first T G i j
    have hSecond : second (T.conn G) = T.mat (second G) :=
      Matrix.ext fun i j => contract_product_second T G i j
    have hBulk (A : Mat3) (D : Axis → Axis → Axis → ℝ) :
        connBulk A D = dot3 A (second D) - dot3 A (first D) := by
      simp only [connBulk, dot3, first, second, Matrix.of_apply, Finset.sum_sub_distrib, mul_sub]
    rw [hBulk, hBulk, hSecond, hFirst, T.mat_dot, T.mat_dot]
  · let contraction (A : Mat3) (D : Axis → Axis → Axis → ℝ) (i : Axis) : ℝ :=
      ∑ j, ∑ k, D i j k * A j k
    let trace (D : Axis → Axis → Axis → ℝ) (i : Axis) : ℝ := ∑ k, D k i k
    have hContraction : contraction (T.mat C) (T.conn G) = T.vec (contraction C G) :=
      funext (T.conn_contract G C)
    have hTrace : trace (T.conn G) = T.vec (trace G) :=
      funext (T.trace_connection_middle G)
    have hFlux (A : Mat3) (D : Axis → Axis → Axis → ℝ) :
        connFlux A D = contraction A D - Aᵀ *ᵥ trace D := by
      funext i
      simp only [connFlux, contraction, trace, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Finset.mul_sum, mul_comm]
    rw [hFlux, hFlux, hContraction, hTrace, T.mat_transpose, T.mat_vec]
    simp only [SpatialSimilarity.vec, Matrix.mulVec_sub]

end QG.Scalar.Measurements.Stations
