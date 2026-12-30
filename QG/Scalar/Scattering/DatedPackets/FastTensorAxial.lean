import QG.Scalar.Scattering.DatedPackets.FittedCubicRotation
import QG.Scalar.Fields.Returns.Laws.RareScalarFilters
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Axial bounds for the three tensor screens on the splitting plane. -/

noncomputable section
open Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields

open private CubicRotation.spatial from QG.Scalar.Scattering.DatedPackets.FittedCubicRotation
open private CubicRotation.mat_transpose CubicRotation.mat_trace from
  QG.Scalar.Scattering.DatedPackets.FittedCubicJetRotation
open private BindingSourceRotation.spatialMatrix_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation

/-- Spatial rotation preserves all three screen equations and bounds
every rotated entry by eighteen. -/
theorem fastTensor_rotated_screen (R : Space3 ≃ₗᵢ[ℝ] Space3) (t : Space3) (v : Fibre)
    (hv : Screen t v) (hbound : ∀ i j, ‖v (tt i j)‖ ≤ 2) :
    let A := (CubicRotation.spatial R).mat (tensorEntries v)
    Aᵀ = A ∧ A.trace = 0 ∧ (∀ i j, ‖A i j‖ ≤ 18) ∧
      ∀ j, ∑ i, (R t i : ℂ) * A i j = 0 := by
  intro A
  let T := CubicRotation.spatial R
  let B := tensorEntries v
  have hSym : Bᵀ = B := by
    ext i j
    exact hv.1 j i
  have hTrace : B.trace = 0 := hv.2.1
  have hCoeff (i j : Axis) : ‖T.R i j‖ ≤ 1 := by
    change ‖(R (axis j) i : ℂ)‖ ≤ 1
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le (R (axis j)) i).trans_eq (by rw [R.norm_map]; simp [axis])
  let b : Axis → ℂ := fun i => (t i : ℂ)
  let bR : Axis → ℂ := fun i => (R t i : ℂ)
  have hMove : T.R *ᵥ b = bR := by
    funext i
    exact BindingSourceRotation.spatialMatrix_coord R t i
  have hBack : bR ᵥ* T.R = b := by
    rw [← Matrix.mulVec_transpose, ← hMove, Matrix.mulVec_mulVec, T.ortho, Matrix.one_mulVec]
  have hOriginal : b ᵥ* B = 0 := by
    funext j
    exact hv.2.2 j
  have hTrans : bR ᵥ* A = 0 := by
    change bR ᵥ* (T.R * B * T.Rᵀ) = 0
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hBack, hOriginal, Matrix.zero_vecMul]
  refine ⟨?_, ?_, ?_, fun j => congrFun hTrans j⟩
  · change (T.mat B)ᵀ = T.mat B
    rw [CubicRotation.mat_transpose, hSym]
  · change (T.mat B).trace = 0
    rw [CubicRotation.mat_trace, hTrace]
  · intro i j
    change ‖T.mat B i j‖ ≤ 18
    rw [T.matrix_entries]
    calc
      _ ≤ ∑ a : Axis, ‖∑ b, (T.R i a * T.R j b) * B a b‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Axis, ∑ _b : Axis, (2 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        simp only [norm_mul]
        have hR : ‖T.R i a‖ * ‖T.R j b‖ ≤ 1 := by
          simpa only [one_mul] using
            mul_le_mul (hCoeff i a) (hCoeff j b) (norm_nonneg _) zero_le_one
        exact (mul_le_mul hR (hbound a b) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by norm_num

private theorem fastTensor_axial_screen (R : Space3 ≃ₗᵢ[ℝ] Space3) (t : Space3) (v : Fibre)
    (hv : Screen t v) (hbound : ∀ i j, ‖v (tt i j)‖ ≤ 2)
    {δ scale : ℝ} (hδ : 0 ≤ δ) (hclose : ‖axis 2 - scale • R t‖ ≤ δ) :
    let A := (CubicRotation.spatial R).mat (tensorEntries v)
    Aᵀ = A ∧ A.trace = 0 ∧ (∀ i j, ‖A i j‖ ≤ 18) ∧
      (∀ i, ‖A 2 i‖ ≤ 54 * δ) ∧ ‖A 2 2‖ ≤ 162 * δ^2 := by
  intro A
  obtain ⟨hSym, hTrace, hA, hTrans⟩ := fastTensor_rotated_screen R t v hv hbound
  let e : Axis → ℂ := fun i => ((axis 2 - scale • R t) i : ℝ)
  have hE (i : Axis) : ‖e i‖ ≤ δ := by
    simpa only [e, Complex.norm_real] using (PiLp.norm_apply_le (axis 2 - scale • R t) i).trans hclose
  have hE' (i : Axis) : e i = (axis 2 i : ℂ) - (scale : ℂ) * (R t i : ℂ) := by
    simp only [e, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_mul]
  have hRow (i : Axis) : (∑ a, e a * A a i) = A 2 i := by
    have hContraction : ∑ a, (R t a : ℂ) * A a i = 0 := hTrans i
    simp only [hE', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hContraction, mul_zero, sub_zero]
    simp [axis, apply_ite]
  have hRowBound (i : Axis) : ‖A 2 i‖ ≤ 54 * δ := by
    rw [← hRow i]
    calc
      _ ≤ ∑ a : Axis, ‖e a * A a i‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Axis, δ * 18 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hE a) (hA a i) (norm_nonneg _) hδ
      _ = _ := by norm_num; ring
  refine ⟨hSym, hTrace, hA, hRowBound, ?_⟩
  rw [← hRow 2]
  calc
    _ ≤ ∑ a : Axis, ‖e a * A a 2‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Axis, δ * (54 * δ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hs : A a 2 = A 2 a := congrArg (fun M : MetricMatrix => M 2 a) hSym
      rw [hs, norm_mul]
      exact mul_le_mul (hE a) (hRowBound a) (norm_nonneg _) hδ
    _ = _ := by norm_num; ring

/-- A single spatial rotation places all three signed momenta within the
gap-controlled axial error, with linear and quadratic bounds for the mixed
and axial tensor entries. -/
theorem fastTensor_axial (k p : Space3) (hk : k ≠ 0) (hp : p ≠ 0) (hq : k + p ≠ 0) :
    let q := k + p
    let u := min ‖k‖ (min ‖p‖ ‖q‖)
    let δ := Real.sqrt (2 * rareSplitGap (k, p) / u)
    ∃ R : Space3 ≃ₗᵢ[ℝ] Space3, ∀ t ∈ ({-k, -p, q} : Set Space3),
      (∀ i : Axis, i ≠ 2 → |R t i| ≤ δ * ‖t‖) ∧
      ∀ v : Fibre, Screen t v → (∀ i j, ‖v (tt i j)‖ ≤ 2) →
        let A := (CubicRotation.spatial R).mat (tensorEntries v)
        Aᵀ = A ∧ A.trace = 0 ∧ (∀ i j, ‖A i j‖ ≤ 18) ∧
          (∀ i, ‖A 2 i‖ ≤ 54 * δ) ∧ ‖A 2 2‖ ≤ 162 * δ^2 := by
  intro q u δ
  let g := rareSplitGap (k, p)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hg : 0 ≤ g := sub_nonneg.mpr (norm_add_le k p)
  have hqNorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hu : 0 < u := lt_min (norm_pos_iff.mpr hk) (lt_min (norm_pos_iff.mpr hp) hqNorm)
  have he : ‖axis (2 : Axis)‖ = 1 := by simp [axis]
  let R : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (q - ‖q‖ • axis 2))ᗮ.reflection
  have hR : R q = ‖q‖ • axis 2 := Submodule.reflection_sub (by simp [norm_smul, he])
  have hsum : R k 2 + R p 2 = ‖q‖ := by
    calc
      _ = R q 2 := by rw [show q = k + p from rfl, map_add]; rfl
      _ = _ := by simp [hR, axis]
  have hcoord (w : Space3) (i : Axis) : |R w i| ≤ ‖w‖ := by
    simpa only [Real.norm_eq_abs, R.norm_map] using PiLp.norm_apply_le (R w) i
  have hclose {w : Space3} (hw : w ≠ 0) (huw : u ≤ ‖w‖) (hproj : ‖w‖ - R w 2 ≤ g) :
      ‖axis 2 - ‖w‖⁻¹ • R w‖ ≤ δ := by
    have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hunit : ‖‖w‖⁻¹ • R w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwNorm.le), R.norm_map,
        inv_mul_cancel₀ hwNorm.ne']
    have hdot : ⟪axis 2, R w⟫_ℝ = R w 2 := by simp [axis, EuclideanSpace.inner_single_left]
    have hsq : ‖axis 2 - ‖w‖⁻¹ • R w‖^2 = 2 * (‖w‖ - R w 2) / ‖w‖ := by
      rw [norm_sub_sq_real, he, hunit, real_inner_smul_right, hdot]
      field_simp [hwNorm.ne']
      ring
    apply (Real.le_sqrt (norm_nonneg _) (by positivity : 0 ≤ 2 * g / u)).mpr
    rw [hsq]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hproj (by norm_num)) hu huw
  have hkProj : ‖k‖ - R k 2 ≤ g := by
    change ‖k‖ - R k 2 ≤ ‖k‖ + ‖p‖ - ‖q‖
    linarith [(le_abs_self (R p 2)).trans (hcoord p 2)]
  have hpProj : ‖p‖ - R p 2 ≤ g := by
    change ‖p‖ - R p 2 ≤ ‖k‖ + ‖p‖ - ‖q‖
    linarith [(le_abs_self (R k 2)).trans (hcoord k 2)]
  have hData (t : Space3) (ht : t ∈ ({-k, -p, q} : Set Space3)) :
      t ≠ 0 ∧ ∃ scale : ℝ, |scale| = ‖t‖⁻¹ ∧ ‖axis 2 - scale • R t‖ ≤ δ := by
    have ht' : t = -k ∨ t = -p ∨ t = q := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    rcases ht' with rfl | rfl | rfl
    · refine ⟨neg_ne_zero.mpr hk, -(‖k‖⁻¹), by simp, ?_⟩
      simpa only [map_neg, neg_smul_neg] using hclose hk (min_le_left _ _) hkProj
    · refine ⟨neg_ne_zero.mpr hp, -(‖p‖⁻¹), by simp, ?_⟩
      simpa only [map_neg, neg_smul_neg] using
        hclose hp ((min_le_right _ _).trans (min_le_left _ _)) hpProj
    · refine ⟨hq, ‖q‖⁻¹, by simp, ?_⟩
      rw [hR, smul_smul, inv_mul_cancel₀ hqNorm.ne', one_smul, sub_self, norm_zero]
      exact hδ
  refine ⟨R, fun t ht => ?_⟩
  obtain ⟨ht₀, scale, hscale, hErr⟩ := hData t ht
  refine ⟨?_, fun v hv hb => fastTensor_axial_screen R t v hv hb hδ hErr⟩
  intro i hi
  have he' : axis 2 i = 0 := by
    simp [axis, hi]
  have hEntry := (PiLp.norm_apply_le (axis 2 - scale • R t) i).trans hErr
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, he', zero_sub, norm_neg,
    Real.norm_eq_abs, abs_mul, hscale, inv_mul_eq_div] at hEntry
  exact (div_le_iff₀ (norm_pos_iff.mpr ht₀)).mp hEntry

end QG.Scalar.Scattering
