import QG.Geometry.Constraints.Sources

/-! The source equations imply the ADM constraints when the metric bounds hold. -/

noncomputable section

open scoped Matrix
namespace QG.Geometry
open ScalarModel

theorem constraints_of_sources {c : Constants} {z : Label} {p : Potentials}
    (hb : ∀ x, ((metric c z p x - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧
      ((2 : ℝ) • (1 : Mat3) - metric c z p x).PosDef))
    (hu : ContDiff ℝ 2 p.u) (hY : ∀ i, ContDiff ℝ 2 (p.Y i))
    (hs : ∀ x, scalarSource c z p x = -grad2 p.u x)
    (hv : ∀ i x, vectorLap p.Y i x = vectorSource c z p i x) :
    Constraints c z p := by
  intro x
  refine ⟨hb x, ?_, ?_⟩
  · have h := hs x
    rw [scalarSource, curvatureRemainder, linear_curvature c z hu] at h
    have he : curvatureVolume (metric c z p) x = c.gamma * kinetic c z p x := by
      linarith only [h]
    have hkin : kinetic c z p x = curvatureVolume (metric c z p) x / c.gamma := by
      rw [he, mul_div_cancel_left₀ _ (gamma_pos c).ne']
    rw [kinetic, curvatureVolume, mul_div_right_comm] at hkin
    linear_combination hkin
  · intro i
    let h := metric c z p
    let P := piTensor c z p
    let D (j : Axis) := ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)
    let A (j : Axis) := z.2.2 x * partialD z.1.2 j x / 2
    have hD : D = (h x)⁻¹ *ᵥ A := by
      funext j
      have hsrc := hv j x
      unfold vectorSource at hsrc
      change (∑ k, (entryD (piTensor c z p) k j k x + ∑ l, gamma3 h x j k l * P x k l)) = _
      rw [Finset.sum_add_distrib, divergence_piTensor c z hY]
      have hterm (k : Axis) :
          (h x)⁻¹ j k * A k = z.2.2 x * ((h x)⁻¹ j k * partialD z.1.2 k x) / 2 := by
        unfold A
        ring
      simp_rw [Matrix.mulVec, dotProduct, hterm, ← Finset.sum_div, ← Finset.mul_sum]
      linear_combination hsrc
    have hI : ((2 : ℝ)⁻¹ • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hpos : (h x).PosDef := by simpa only [sub_add_cancel] using (hb x).1.add hI
    have hunit : IsUnit (h x).det := isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
    have he : h x *ᵥ D = A := by
      rw [hD, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hrow := congrFun he i
    change (∑ j, h x i j * D j) = z.2.2 x * partialD z.1.2 i x / 2 at hrow
    change -2 * (∑ j, h x i j * D j) + z.2.2 x * partialD z.1.2 i x = 0
    linear_combination -2 * hrow

private theorem matrix_quadratic_bound {A : Mat3} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖A i j‖ ≤ r) (u : Axis → ℝ) :
    ‖u ⬝ᵥ (A *ᵥ u)‖ ≤ (3 * r) * (u ⬝ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, ‖u i * (A i j * u j)‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, (r * ((u i) ^ 2 + (u j) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hp : ‖u i‖ * ‖u j‖ ≤ ((u i) ^ 2 + (u j) ^ 2) / 2 := by
        simp only [Real.norm_eq_abs]
        nlinarith only [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
      simp only [norm_mul]
      calc
        _ ≤ ‖u i‖ * (r * ‖u j‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)) (norm_nonneg _)
        _ = r * (‖u i‖ * ‖u j‖) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hp hr).trans_eq (by ring)
    _ = _ := by
      simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, sq]
      ring

theorem small_metric_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Mat3, M.IsSymm → (∀ i j, ‖M i j - kr i j‖ < δ) →
      (M - (2 : ℝ)⁻¹ • (1 : Mat3)).PosDef ∧ ((2 : ℝ) • (1 : Mat3) - M).PosDef := by
  refine ⟨1 / 12, by norm_num, fun M hM hsmall => ?_⟩
  let r : ℝ := 1 / 12
  have hE (i j : Axis) : ‖(M - 1) i j‖ ≤ r := by
    simpa only [Matrix.sub_apply, Matrix.one_apply, kr] using (hsmall i j).le
  have hsym : (1 : Mat3).IsSymm := Matrix.isSymm_one
  have hquad (u : Axis → ℝ) :
      (3 / 4 : ℝ) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u) ∧
        u ⬝ᵥ (M *ᵥ u) ≤ (5 / 4 : ℝ) * (u ⬝ᵥ u) := by
    have he := matrix_quadratic_bound (by norm_num : 0 ≤ r) hE u
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Real.norm_eq_abs, abs_le] at he
    dsimp [r] at he
    exact ⟨by linarith only [he.1], by linarith only [he.2]⟩
  have hself (u : Axis → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Mat3).PosDef).dotProduct_mulVec_pos hu
  constructor
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (hM.sub (hsym.smul _))) fun u hu => ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith only [(hquad u).1, hself u hu]
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr ((hsym.smul _).sub hM)) fun u hu => ?_
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith only [(hquad u).2, hself u hu]

end QG.Geometry
