import QG.Scalar.Measurements.Stations.Pulses.StationPortCoordinates

/-! Contractions on the moving plane. In the vacuum term the dimension
of the ambient span drops out. The residual term of a sharp swap is zero. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Matrix InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Canonical.StationFlags

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {α β ι κ : Type} [Fintype α] [Fintype β]

theorem station_contract_trace [Fintype ι] (B V : Matrix ι ι ℝ) :
    ∑ i, ∑ j, B i j * V i j = (B * V.transpose).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

theorem station_contract_gram [Fintype ι] [Fintype κ]
    (B : Matrix ι ι ℝ) (X : Matrix κ ι ℝ) :
    ∑ i, ∑ j, B i j * ∑ l, X l i * X l j = (X * B * X.transpose).trace := by
  have h : ∀ i j, (∑ l, X l i * X l j) = (X.transpose * X) i j := by
    simp [Matrix.mul_apply]
  simp_rw [h]
  rw [station_contract_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle]

private theorem contract_block (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (V : Matrix (AxisIndex α) (AxisIndex α) ℝ) :
    (D * symplecticAdjoint A * (-symplecticMatrix α) * V).trace =
      -(symplecticMatrix β * (A.transpose * V * D)).trace := by
  rw [Matrix.mul_assoc D, station_adjoint_mul_J, Matrix.mul_assoc D,
    Matrix.trace_mul_comm, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.trace_neg]
  simp only [Matrix.mul_assoc]

theorem station_quadratic_trace (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (V : Matrix (AxisIndex α) (AxisIndex α) ℝ) (hV : V.transpose = V) :
    (stationQuadraticMatrix A D * V).trace =
      (1/4:ℝ) * (-2 * (symplecticMatrix β * (A.transpose * V * D)).trace +
        (symplecticMatrix β * (A.transpose * V * A * (symplecticAdjoint A * D))).trace) := by
  have h : (symplecticMatrix β * (D.transpose * V * A)).trace =
      -(symplecticMatrix β * (A.transpose * V * D)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hV, station_symplectic_transpose,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm, Matrix.mul_assoc A.transpose]
  simp only [stationQuadraticMatrix, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.sub_mul, Matrix.trace_sub, contract_block, h]
  rw [← Matrix.mul_assoc _ A (symplecticAdjoint A * D)]
  ring

variable {f : AxisIndex α → Amp} {g : AxisIndex β → Amp}

theorem stationCov_residual_mul
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) :
    let r i := stationReturnedResidual g (f i)
    stationCov r r * A = 0 := by
  intro r
  let X := symplecticAdjoint A
  let z (j : AxisIndex α) := ∑ l, X l j • g l
  have hz j : Amplitude (z j) := (stationAxis_sum g (stationAxis_valid hg) _).1
  have hr (j) : Amplitude (r j) :=
    (stationReturnedResidual_orthogonal g hg (stationAxis_valid hf j)).1
  have he (j) : r j = f j - z j := by
    simp only [r,stationReturnedResidual,z,X,stationReturnedCoeff_matrix hf hg A hA,
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [add_comm]
  have hcov : stationCov r r = stationCov r f - stationCov r g * X := by
    rw [(stationPair_mul (g := z) (stationAxis_valid hg) hr X
      (fun _ => EventuallyEq.rfl)).1]
    ext i j
    simp only [Matrix.sub_apply,stationCov]
    rw [← ampLp_inner (hr i) (hr j), he j, ampLp_sub (stationAxis_valid hf j) (hz j),
      inner_sub_right, ampLp_inner (hr i) (stationAxis_valid hf j),
      ampLp_inner (hr i) (hz j), Complex.sub_re, mul_sub]
  rw [hcov, Matrix.sub_mul, Matrix.mul_assoc, show X * A = 1 from
    (stationSkew_coordinates hf hg A hA).2, Matrix.mul_one,
    (stationPair_mul (stationAxis_valid hf) hr A hA).1, sub_self]

theorem station_residual_trace
    (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A D : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i) :
    let r i := stationReturnedResidual g (f i)
    (stationQuadraticMatrix A D * stationCov r r).trace = 0 := by
  intro r
  have h : A.transpose * stationCov r r = 0 := by
    simpa only [Matrix.transpose_mul, stationCov_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose (stationCov_residual_mul hf hg A hA)
  rw [station_quadratic_trace A D _ (stationCov_transpose r r), h]
  simp

end QG.Scalar.Measurements.Stations
