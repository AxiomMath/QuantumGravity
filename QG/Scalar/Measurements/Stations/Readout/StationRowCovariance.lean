import QG.Scalar.Measurements.Stations.Pulses.StationPrefixForm

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Canonical.StationFlags MeasureTheory
open Filter
open scoped Classical BigOperators Matrix Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The matrix of the updated field has the chronological covariance, and its
cross covariance with any unused port still vanishes. -/
theorem stationRowCovariance {ι κ α β : Type} [Fintype α] [Fintype β]
    {I : Finset ι} {I' : Finset κ} {C : Amp → Amp → ℝ} (hC : StationCovariance C)
    {f : AxisIndex β → Amp} (hf : Shift (fun i => f (i,false)) (fun i => f (i,true)))
    {g : AxisIndex ↥I → Amp} (hg : Shift (fun i => g (i,false)) (fun i => g (i,true)))
    (A : Matrix (AxisIndex β) (AxisIndex ↥I) ℝ)
    (hA : ∀ j, g j =ᵐ[volume] ∑ i, A i j • f i)
    (P : Matrix (AxisIndex α) (AxisIndex β) ℝ)
    (Z : Matrix (AxisIndex α) (AxisIndex ↥I) ℝ)
    (W : Matrix (AxisIndex α) (AxisIndex α) ℝ) (d : ℝ)
    (hW : Wᵀ = W) (hP : Pᵀ * W * P = stationCovMatrix C f f)
    (hZ : Zᵀ * W * Z = d • (1 : Matrix (AxisIndex ↥I) (AxisIndex ↥I) ℝ))
    (hCross : Pᵀ * W * Z = 0) :
    let P' := P + (Z-P*A)*symplecticAdjoint A
    (P')ᵀ * W * P' = stationCovMatrix (stationPrefixCovariance d g C) f f ∧
    ∀ (B : Matrix (AxisIndex α) (AxisIndex ↥I') ℝ),
      Pᵀ * W * B = 0 → Zᵀ * W * B = 0 → (P')ᵀ * W * B = 0 := by
  intro P'
  let S := symplecticAdjoint A
  let T := 1 - A * S
  let u (j : AxisIndex β) := stationReturnedResidual g (f j)
  have hExpand (j : AxisIndex β) :
      f j - ∑ l, S l j • (∑ i, A i l • f i) = ∑ i, T i j • f i := by
    have hComp : (∑ l, S l j • (∑ i, A i l • f i)) = ∑ i, (A * S) i j • f i := by
      simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm (S l j)]
    rw [hComp]
    simp only [T, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
    simp [Matrix.one_apply, ite_smul]
  have hRes (j : AxisIndex β) : u j =ᵐ[volume] ∑ i, T i j • f i := by
    have hPhysical : u j = f j - ∑ l, S l j • g l := by
      simp only [u, stationReturnedResidual_eq, stationPortProjection,
        stationReturnedCoeff_matrix hf hg A hA, S]
    rw [hPhysical, ← hExpand j]
    apply EventuallyEq.rfl.sub
    filter_upwards [eventually_all.2 hA] with t ht
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simpa only [Finset.sum_apply, Pi.smul_apply] using
      congrArg (S l j • ·) (ht l)
  have hfValid := stationAxis_valid hf
  have huValid (i : AxisIndex β) : Amplitude (u i) :=
    (stationReturnedResidual_orthogonal g hg (hfValid i)).1
  have hLeft : Tᵀ * stationCovMatrix C f f = stationCovMatrix C u f := by
    simpa only [Matrix.transpose_mul, hC.transpose] using
      congrArg Matrix.transpose (hC.mul (z := f) hfValid hfValid T hRes)
  have hResidual : Tᵀ * stationCovMatrix C f f * T = stationCovMatrix C u u := by
    rw [hLeft, hC.mul (z := u) hfValid huValid T hRes]
  have hStep : P' = P * T + Z * S := by
    dsimp only [P', T, S]
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hCross' : Zᵀ * W * P = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hW, Matrix.transpose_zero,
      Matrix.mul_assoc] using congrArg Matrix.transpose hCross
  have hPull {σ τ : Type} [Fintype σ] [Fintype τ]
      (F : Matrix (AxisIndex α) σ ℝ) (U : Matrix σ (AxisIndex β) ℝ)
      (H : Matrix (AxisIndex α) τ ℝ) (V : Matrix τ (AxisIndex β) ℝ) :
      (F * U)ᵀ * W * (H * V) = Uᵀ * (Fᵀ * W * H) * V := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  constructor
  · simp only [hStep, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, hPull, hCross,
      hCross', hP, hZ, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hResidual,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, stationCovMatrix, stationPrefixCovariance, u, S,
      stationReturnedCoeff_matrix hf hg A hA]
  · intro B hPB hZB
    simp only [hStep, Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Pᵀ W B, ← Matrix.mul_assoc Zᵀ W B, hPB, hZB,
      Matrix.mul_zero, Matrix.mul_zero, add_zero]

end QG.Scalar.Measurements.Stations
