import QG.Scalar.Fields.SplitStress.LabSplitFrame
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-! Uniform bounds for the spatial stress frame near the flat metric. -/

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private theorem labSplit_spectrum_lower {h : Mat3}
    (hclose : ∀ i j, |h i j - (1 : Mat3) i j| ≤ 3 / 16)
    {x : ℝ} (hx : x ∈ spectrum ℝ h) : 7 / 16 ≤ x := by
  have hxLin : x ∈ spectrum ℝ h.toLin' := by rwa [Matrix.spectrum_toLin']
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.HasEigenvalue.of_mem_spectrum hxLin)
  have hdiag : (13 / 16 : ℝ) ≤ h k k := by
    have hk' := (abs_le.mp (hclose k k)).1
    rw [Matrix.one_apply_eq] at hk'
    linarith
  have hsum : (∑ i ∈ Finset.univ.erase k, ‖h k i‖) ≤ 3 / 8 := by
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase k, (3 / 16 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hne : k ≠ i := (Finset.mem_erase.mp hi).1.symm
        simpa only [Matrix.one_apply_ne hne, sub_zero, Real.norm_eq_abs] using hclose k i
      _ = _ := by
        norm_num [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Axis]
  rw [Metric.mem_closedBall, Real.dist_eq] at hk
  linarith [(abs_le.mp (hk.trans hsum)).1]

/-- A common bound controls the inverse volume factor and all frame entries
within the laboratory's entrywise tolerance of the flat spatial metric. -/
theorem labSplit_frame_price :
    ∃ B ≥ (0 : ℝ), ∀ h : Mat3, h.PosDef →
      (∀ i j, |h i j - (1 : Mat3) i j| ≤ 3 / 16) →
      (Real.sqrt h.det)⁻¹ ≤ B ∧ ∀ i j, |labSplitFrame h i j| ≤ B := by
  refine ⟨4, by norm_num, fun h hh hclose => ?_⟩
  have hspec {x : ℝ} (hx : x ∈ spectrum ℝ h) : 7 / 16 ≤ x :=
    labSplit_spectrum_lower hclose hx
  constructor
  · have hdet : (7 / 16 : ℝ) ^ 3 ≤ h.det := by
      rw [hh.isHermitian.det_eq_prod_eigenvalues]
      change (7 / 16 : ℝ) ^ 3 ≤ ∏ k : Axis, hh.isHermitian.eigenvalues k
      calc
        _ = ∏ _ : Axis, (7 / 16 : ℝ) := by
          simp only [Axis, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num)
          (fun k _ => hspec (hh.isHermitian.eigenvalues_mem_spectrum_real k))
    have hs : (4 : ℝ)⁻¹ ≤ Real.sqrt h.det :=
      Real.le_sqrt_of_sq_le ((by norm_num : ((4 : ℝ)⁻¹) ^ 2 ≤ (7 / 16 : ℝ) ^ 3).trans hdet)
    calc
      _ ≤ ((4 : ℝ)⁻¹)⁻¹ := inv_anti₀ (by norm_num) hs
      _ = _ := inv_inv _
  · let E := labSplitFrame h
    have hLo : (h - (7 / 16 : ℝ) • (1 : Mat3)).PosSemidef := by
      rw [← Algebra.algebraMap_eq_smul_one, ← Matrix.le_iff]
      exact (algebraMap_le_iff_le_spectrum hh.isHermitian).2 fun _ hx => hspec hx
    have hRow := hLo.mul_mul_conjTranspose_same E
    have hFrame : E * h * E.transpose = 1 := (labSplit_frame hh).2
    rw [conjTranspose_eq_transpose_of_trivial, mul_sub, sub_mul, mul_smul_comm,
      mul_one, smul_mul_assoc, hFrame] at hRow
    intro i j
    have hdiag := hRow.diag_nonneg (i := i)
    have hread : (E * E.transpose) i i = ∑ k, (E i k) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, hread] at hdiag
    have hsum : (∑ k, (E i k) ^ 2) ≤ 16 / 7 := by linarith
    have hentry : (E i j) ^ 2 ≤ ∑ k, (E i k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (E i k)) (Finset.mem_univ j)
    calc
      |E i j| ≤ Real.sqrt ((2 : ℝ) ^ 2) :=
        Real.abs_le_sqrt (hentry.trans (hsum.trans (by norm_num)))
      _ = 2 := Real.sqrt_sq (by norm_num)
      _ ≤ 4 := by norm_num

end QG.Scalar.Fields
