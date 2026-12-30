import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPhysical

/-! Pointwise gap bounds for the tensor-incident two-scalar vertex. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Fields

open private transverse_sq tt_rank_one_bound from QG.Scalar.Fields.Returns.Laws.RareSymbol
open private daughterScreen_swap splittingSum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

/-- The transverse part of a daughter is controlled by the splitting gap. -/
theorem fastTensor_transverse (k p : Space3) (h : k + p ≠ 0) :
    ‖transverse (k + p) k‖^2 ≤ 2 * ‖k‖ * rareSplitGap (k, p) := by
  let t := ⟪k + p, k⟫_ℝ / ‖k + p‖
  have hq : 0 < ‖k + p‖ := norm_pos_iff.mpr h
  have ht : t ≤ ‖k‖ := (div_le_iff₀ hq).mpr
    (by simpa only [mul_comm] using real_inner_le_norm (k + p) k)
  have hp : ⟪k + p, p⟫_ℝ / ‖k + p‖ ≤ ‖p‖ := (div_le_iff₀ hq).mpr
    (by simpa only [mul_comm] using real_inner_le_norm (k + p) p)
  have hsum : t + ⟪k + p, p⟫_ℝ / ‖k + p‖ = ‖k + p‖ := by
    dsimp only [t]
    rw [← add_div, ← inner_add_right, real_inner_self_eq_norm_sq, pow_two,
      mul_div_cancel_right₀ _ hq.ne']
  have hgap : ‖k‖ - t ≤ rareSplitGap (k, p) := by
    change ‖k‖ - t ≤ ‖k‖ + ‖p‖ - ‖k + p‖
    linarith
  rw [transverse_sq _ _ h, ← div_pow]
  change ‖k‖^2 - t^2 ≤ 2 * ‖k‖ * rareSplitGap (k, p)
  calc
    _ = (‖k‖ + t) * (‖k‖ - t) := by ring
    _ ≤ _ := mul_le_mul (by linarith) hgap (sub_nonneg.mpr ht) (by positivity)

private theorem fastTensor_screen_div_gap (k p : Space3) (h : k + p ≠ 0) (i j : Axis) :
    |TTproject (k + p) (Matrix.of fun a b => k a * k b) i j| / rareSplitGap (k, p) ≤
      4 * Real.sqrt (‖k‖ * ‖p‖) := by
  let T := TTproject (k + p) (Matrix.of fun a b => k a * k b) i j
  let g := rareSplitGap (k, p)
  have hg : 0 ≤ g := sub_nonneg.mpr (norm_add_le k p)
  have hleft (a b : Space3) (hab : a + b ≠ 0) :
      |TTproject (a + b) (Matrix.of fun l m => a l * a m) i j| ≤
        4 * ‖a‖ * rareSplitGap (a, b) :=
    (tt_rank_one_bound (a + b) a hab i j).trans
      ((mul_le_mul_of_nonneg_left (fastTensor_transverse a b hab) (by norm_num)).trans_eq (by ring))
  have hright : |T| ≤ 4 * ‖p‖ * g := by
    dsimp only [T, g]
    rw [daughterScreen_swap k p h i j]
    simpa only [rareSplitGap, Prod.fst, Prod.snd, add_comm p k, add_comm ‖p‖ ‖k‖] using
      hleft p k (by rwa [add_comm])
  have hmin : |T| ≤ 4 * min ‖k‖ ‖p‖ * g := by
    rcases le_total ‖k‖ ‖p‖ with hkp | hpk
    · rw [min_eq_left hkp]
      exact hleft k p h
    · rw [min_eq_right hpk]
      exact hright
  have hrad : min ‖k‖ ‖p‖ ≤ Real.sqrt (‖k‖ * ‖p‖) := by
    apply (Real.le_sqrt (le_min (norm_nonneg _) (norm_nonneg _)) (by positivity)).mpr
    rw [pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  apply div_le_of_le_mul₀ hg (by positivity)
  exact hmin.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad (by norm_num)) hg)

/-- Dividing the tensor merge coefficient by the frequency gap leaves only
an inverse square-root cost in the summed momentum. -/
theorem fastTensor_merge_price (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (z : Space3 × Space3), z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ i j : Axis, ‖rareReturn_tensorScalarVertex c i j z / (rareSplitGap z : ℂ)‖ ≤
        C / Real.sqrt ‖z.1 + z.2‖ := by
  let Z : ℝ := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  let N := |(-c.kappa * Real.sqrt c.hbar)|
  let C := 4 * N / Z
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hN : 0 ≤ N := abs_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C + 1, by positivity, ?_⟩
  rintro ⟨k, p⟩ hk hp hq i j
  let q := k + p
  let g := rareSplitGap (k, p)
  let S := splittingSum (k, p)
  let T := TTproject q (Matrix.of fun a b => k a * k b) i j
  have hkp : 0 < ‖k‖ * ‖p‖ := mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr hp)
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hg : 0 ≤ g := sub_nonneg.mpr (norm_add_le k p)
  have hS : 0 < S := by
    change 0 < ‖k‖ + ‖p‖ + ‖q‖
    positivity
  have hgS : g ≤ S := by
    change ‖k‖ + ‖p‖ - ‖q‖ ≤ ‖k‖ + ‖p‖ + ‖q‖
    linarith
  have hratio₀ : 0 ≤ 1 + g / S := by positivity
  have hratio : 1 + g / S ≤ 2 := by linarith [(div_le_one hS).mpr hgS]
  have hAdd : q + -p = k := by dsimp only [q]; abel
  have hForm : rareReturn_tensorScalarVertex c i j (k, p) / (g : ℂ) =
      (rarePairPrefactor c (q, -p) i j / (g : ℂ)) / 2 * ((1 + g / S : ℝ) : ℂ) := by
    unfold rareReturn_tensorScalarVertex
    change rarePairPrefactor c (q, -p) i j / 2 * ((1 + g / S : ℝ) : ℂ) / (g : ℂ) = _
    simp only [div_eq_mul_inv]
    ring
  change ‖rareReturn_tensorScalarVertex c i j (k, p) / (g : ℂ)‖ ≤ (C + 1) / Real.sqrt ‖q‖
  rw [hForm, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hratio₀]
  calc
    _ ≤ ‖rarePairPrefactor c (q, -p) i j / (g : ℂ)‖ / 2 * 2 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ‖rarePairPrefactor c (q, -p) i j / (g : ℂ)‖ := div_mul_cancel₀ _ (by norm_num)
    _ = N * (|T| / g) / (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖q‖)) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg]
      simp only [rarePairPrefactor, hAdd, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      change |(-c.kappa * Real.sqrt c.hbar) * T / (Z * Real.sqrt (‖q‖ * ‖p‖ * ‖k‖))| / g = _
      rw [show ‖q‖ * ‖p‖ * ‖k‖ = (‖k‖ * ‖p‖) * ‖q‖ by ring, Real.sqrt_mul hkp.le,
        abs_div, abs_of_nonneg (show 0 ≤ Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖q‖) by positivity),
        abs_mul]
      dsimp only [N]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ N * (4 * Real.sqrt (‖k‖ * ‖p‖)) /
          (Z * (Real.sqrt (‖k‖ * ‖p‖) * Real.sqrt ‖q‖)) := by
      gcongr
      exact fastTensor_screen_div_gap k p hq i j
    _ = C / Real.sqrt ‖q‖ := by
      dsimp only [C]
      field_simp [hZ.ne', (Real.sqrt_pos.mpr hkp).ne', (Real.sqrt_pos.mpr hq').ne']
    _ ≤ (C + 1) / Real.sqrt ‖q‖ :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

/-- The physical Wick-shell coefficient carries the same bound with its
factor of `ħ`. -/
theorem fastTensor_physical_merge_price (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (z : Space3 × Space3), z.1 ≠ 0 → z.2 ≠ 0 → z.1 + z.2 ≠ 0 →
      ∀ i j : Axis,
        ‖relativeEntry_wickShell_physicalVertex c sc sc (tt i j) (wickVertexPlane z) /
          (rareSplitGap z : ℂ)‖ ≤ c.hbar * C / Real.sqrt ‖z.1 + z.2‖ := by
  obtain ⟨C, hC, hbound⟩ := fastTensor_merge_price c
  refine ⟨C, hC, fun z hk hp hq i j => ?_⟩
  rw [relativeEntry_wickShell_physicalTensorIncident_plane c z i j hq,
    mul_div_assoc, norm_mul, Complex.norm_real, Real.norm_of_nonneg c.quantum.le]
  exact (mul_le_mul_of_nonneg_left (hbound z hk hp hq i j) c.quantum.le).trans_eq (by ring)

end QG.Scalar.Scattering
