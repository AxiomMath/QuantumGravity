import QG.Scalar.Laboratory.Communication.WorkingSpace.MatrixDamping
import QG.Scalar.Laboratory.Communication.WorkingSpace.WriterGraph

/-! Uniform comparison of occupation writers with the same action on
column addresses, in both the forward and adjoint directions. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.WriterGraph

open ScalarModel OccupationSeries

set_option autoImplicit false

variable {ι : Type} [Fintype ι] {H : Hilbert}

/-- The forward and adjoint writer comparisons use the same summable
majorant even though the adjoint uses the image address as its input. -/
theorem difference_bounds_of_coefficients
    (D' D : Columns H (ι → ℕ)) (U : Unitary H H) (v : H.E) (d : ℕ)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) {W' W : Op H} {f : (ι → ℕ) → ι → ℕ}
    (hf : WeightControlled f)
    (hW' : ∀ a u, W' (D'.V a u) = D'.V (f a) u)
    (hW : ∀ a u, W (D.V a u) = D.V (f a) u)
    (hMatrix : ∀ a b,
      ‖matrixUnit D' a b (U v) - U (matrixUnit D a b v)‖ ≤ δ * wt a ^ d * wt b ^ d)
    (hLeft : ∀ b, ‖(D'.V b).toContinuousLinearMap.adjoint (U v)‖ ≤ B / wt b ^ matrixDampingOrder ι d)
    (hRight : ∀ b, ‖(D.V b).toContinuousLinearMap.adjoint v‖ ≤ B / wt b ^ matrixDampingOrder ι d) :
    ‖W' (U v) - U (W v)‖ ≤ Real.sqrt (2 * δ * B) * factor ι d ∧
      ‖W'.adjoint (U v) - U (W.adjoint v)‖ ≤ Real.sqrt (2 * δ * B) * factor ι d := by
  obtain ⟨hFor', hAdj'⟩ := writer_hasSum D' W' f hW' (U v)
  obtain ⟨hFor, hAdj⟩ := writer_hasSum D W f hW v
  let A := Real.sqrt (2 * δ * B) * growth ι ^ d
  have hA : 0 ≤ A :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (zero_le_one.trans growth_ge_one) _)
  have hSumBound {g : (ι → ℕ) → H.E} {w : H.E} (hs : HasSum g w) (hg : ∀ a, ‖g a‖ ≤ A * decay a) :
      ‖w‖ ≤ Real.sqrt (2 * δ * B) * factor ι d := by
    have hMajorant := (decay_summable (ι := ι)).mul_left A
    have hNorm : Summable (fun a => ‖g a‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hMajorant
    calc
      _ = ‖∑' a, g a‖ := by rw [hs.tsum_eq]
      _ ≤ ∑' a, ‖g a‖ := norm_tsum_le_tsum_norm hNorm
      _ ≤ ∑' a, A * decay a := hNorm.tsum_le_tsum hg hMajorant
      _ = _ := by rw [tsum_mul_left, factor, ← mul_assoc]
  refine ⟨hSumBound (hFor'.sub (hFor.mapL (unitaryOp U))) ?_, hSumBound (hAdj'.sub (hAdj.mapL (unitaryOp U))) ?_⟩
  · intro a
    exact matrixUnit_difference_le_decay D' D U v d hδ hB growth_ge_one (hf a).2
      (hMatrix (f a) a) (hLeft a) (hRight a)
  · intro a
    have hGrowth : wt a ≤ growth ι * wt (f a) :=
      (hf a).1.trans (le_mul_of_one_le_left (wt_pos (f a)).le growth_ge_one)
    exact (matrixUnit_difference_le_decay D' D U v d hδ hB growth_ge_one hGrowth
      (hMatrix a (f a)) (hLeft (f a)) (hRight (f a))).trans
      (mul_le_mul_of_nonneg_left (decay_anti (hf a).1) hA)

/-- Occupation-multiplied vectors with a common norm bound suffice for both
writer comparisons. -/
theorem difference_bounds (D' D : Columns H (ι → ℕ)) (U : Unitary H H) (v : H.E) (d : ℕ)
    {δ B : ℝ} (hδ : 0 ≤ δ) {W' W : Op H} {f : (ι → ℕ) → ι → ℕ}
    (hf : WeightControlled f)
    (hW' : ∀ a u, W' (D'.V a u) = D'.V (f a) u)
    (hW : ∀ a u, W (D.V a u) = D.V (f a) u)
    (hMatrix : ∀ a b,
      ‖matrixUnit D' a b (U v) - U (matrixUnit D a b v)‖ ≤ δ * wt a ^ d * wt b ^ d)
    (hLeft : ∃ z : H.E, ‖z‖ ≤ B ∧ ∀ b, (D'.V b).toContinuousLinearMap.adjoint z =
      wt b ^ matrixDampingOrder ι d • (D'.V b).toContinuousLinearMap.adjoint (U v))
    (hRight : ∃ z : H.E, ‖z‖ ≤ B ∧ ∀ b, (D.V b).toContinuousLinearMap.adjoint z =
      wt b ^ matrixDampingOrder ι d • (D.V b).toContinuousLinearMap.adjoint v) :
    ‖W' (U v) - U (W v)‖ ≤ Real.sqrt (2 * δ * B) * factor ι d ∧
      ‖W'.adjoint (U v) - U (W.adjoint v)‖ ≤ Real.sqrt (2 * δ * B) * factor ι d := by
  obtain ⟨z', hz', hDamp'⟩ := hLeft
  obtain ⟨z, hz, hDamp⟩ := hRight
  exact difference_bounds_of_coefficients D' D U v d hδ ((norm_nonneg z).trans hz) hf hW' hW hMatrix
    (columnCoeff_norm_le_of_damped hz' hDamp') (columnCoeff_norm_le_of_damped hz hDamp)

end QG.Scalar.Measurements.Laboratory.WriterGraph
