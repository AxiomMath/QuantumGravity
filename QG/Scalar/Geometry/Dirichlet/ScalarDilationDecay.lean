import QG.Geometry.Constraints.Morrey
import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceInfrared

/-! A physical (L^1) bound for the exact coordinate dilation of scalar data. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Geometry

open ScalarModel
open private fderiv_bound from QG.Geometry.Constraints.Morrey

private theorem bracket_pos (x : Space3) : 0 < bracket x := by unfold bracket; positivity

private theorem bracket_dilate_ge (x : Space3) {t : ℝ} (ht : 1 / 2 ≤ t) :
    bracket x ≤ 2 * bracket (t • x) := by
  have ht₀ : 0 ≤ t := by linarith
  have hs : ‖x‖ ≤ 2 * ‖t • x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht₀]
    nlinarith [mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (norm_nonneg x)]
  unfold bracket
  calc
    _ ≤ Real.sqrt (4 * (1 + ‖t • x‖ ^ 2)) :=
      Real.sqrt_le_sqrt (by nlinarith [pow_le_pow_left₀ (norm_nonneg x) hs 2])
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]; norm_num

set_option maxHeartbeats 1000000 in
theorem dilation_quotient_physical_bound {F : Function3} (hF : ContDiff ℝ 1 F)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h0 : ∀ x, |F x| ≤ B / bracket x ^ 4)
    (h1 : ∀ x i, |partialD F i x| ≤ D / bracket x ^ 5)
    {L : ℝ} (hL : L ∈ Icc (1 / 2 : ℝ) 2) (x : Space3) :
    |L⁻¹ * F (L⁻¹ • x) - F x| ≤ (32 * (B + 3 * D) / bracket x ^ 4) * |L - 1| := by
  let G (t : ℝ) := t * F (t • x)
  let g (t : ℝ) := F (t • x) + fderiv ℝ F (t • x) (t • x)
  let I := Icc (1 / 2 : ℝ) 2
  have hderiv (t : ℝ) : HasDerivAt G (g t) t := by
    have hX : HasDerivAt (fun u : ℝ => u • x) x t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
    have hC := (hF.differentiable (by norm_num) (t • x)).hasFDerivAt.comp_hasDerivAt t hX
    have h := (hasDerivAt_id t).mul hC
    simpa only [G, g, id, Function.comp_def, one_mul, map_smul, smul_eq_mul, Pi.mul_def] using h
  have hg (t : ℝ) (ht : t ∈ I) : ‖g t‖ ≤ 16 * (B + 3 * D) / bracket x ^ 4 := by
    let z := t • x
    have hz : 0 < bracket z := bracket_pos z
    have hnorm : ‖z‖ ≤ bracket z := Real.le_sqrt_of_sq_le (by linarith)
    have hdir : ‖fderiv ℝ F z z‖ ≤ 3 * D / bracket z ^ 4 := by
      refine (fderiv_bound F z z hnorm).trans ?_
      calc
        _ ≤ bracket z * ∑ _ : Axis, D / bracket z ^ 5 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
            simpa only [Real.norm_eq_abs] using h1 z i) hz.le
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Axis, Fintype.card_fin, Nat.cast_ofNat]
          field_simp [hz.ne']
    have hscale := pow_le_pow_left₀ (bracket_pos x).le (bracket_dilate_ge x ht.1) 4
    have hinv : (bracket z ^ 4)⁻¹ ≤ 16 * (bracket x ^ 4)⁻¹ := by
      have hpow : bracket x ^ 4 ≤ 16 * bracket z ^ 4 := by
        simpa only [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num, z] using hscale
      calc
        _ = 16 * (16 * bracket z ^ 4)⁻¹ := by field_simp [hz.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (bracket_pos x) _) hpow) (by norm_num)
    calc
      _ ≤ ‖F z‖ + ‖fderiv ℝ F z z‖ := norm_add_le _ _
      _ ≤ (B + 3 * D) / bracket z ^ 4 := by
        rw [add_div]
        exact add_le_add (by simpa only [Real.norm_eq_abs] using h0 z) hdir
      _ ≤ 16 * (B + 3 * D) / bracket x ^ 4 := by
        simp only [div_eq_mul_inv]
        calc
          _ ≤ (B + 3 * D) * (16 * (bracket x ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = _ := by ring
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL.1
  have ht : L⁻¹ ∈ I := by
    change 1 / 2 ≤ L⁻¹ ∧ L⁻¹ ≤ 2
    exact ⟨(le_inv_comm₀ (by norm_num : 0 < (1 / 2 : ℝ)) hLp).mpr (by norm_num; exact hL.2),
      (inv_le_comm₀ hLp (by norm_num : 0 < (2 : ℝ))).mpr (by norm_num; exact hL.1)⟩
  have hG := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) hg (show 1 ∈ I by norm_num [I]) ht
  have hdist : |L⁻¹ - 1| ≤ 2 * |L - 1| := by
    rw [show L⁻¹ - 1 = L⁻¹ * (1 - L) by field_simp [hLp.ne'],
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hLp.le), abs_sub_comm 1]
    exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
  change |G L⁻¹ - F x| ≤ _
  calc
    _ ≤ (16 * (B + 3 * D) / bracket x ^ 4) * |L⁻¹ - 1| := by
      simpa only [G, Real.norm_eq_abs, inv_one, one_smul, one_mul] using hG
    _ ≤ (16 * (B + 3 * D) / bracket x ^ 4) * (2 * |L - 1|) :=
      mul_le_mul_of_nonneg_left hdist (by unfold bracket; positivity)
    _ = _ := by ring

end QG.Scalar.Geometry
