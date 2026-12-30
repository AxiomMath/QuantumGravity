import QG.Scalar.Laboratory.Communication.Controllers.TriangleLipschitz
import QG.Scalar.Laboratory.Communication.Controllers.Interaction

/-! Separate rotation and translation estimates on the range of a dial give
a global operator norm bound for the cutoff conjugation. -/

noncomputable section
open scoped NNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson QG.Scalar.Laboratory.LabTriangle
open private moved_eq movedUnitary translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {d : Op x.H}

private theorem moved_norm_le (S : ℝ) (X : Forty) : ‖moved x triangle S X‖ ≤ 1 := by
  rw [moved_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖movedUnitary x S X v‖ ≤ 1 * ‖v‖
  rw [LinearIsometryEquiv.norm_map, one_mul]

private theorem conjugate_norm_le {A : Op x.H} (hA : ‖A‖ ≤ 1) :
    ‖A * d * star A‖ ≤ ‖d‖ := by
  calc
    _ ≤ ‖A * d‖ * ‖star A‖ := norm_mul_le _ _
    _ ≤ ‖A * d‖ := by rw [norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) hA
    _ ≤ ‖A‖ * ‖d‖ := norm_mul_le _ _
    _ ≤ ‖d‖ := mul_le_of_le_one_left (norm_nonneg _) hA

private theorem conjugate_sub_le {A B : Op x.H} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hd : IsSelfAdjoint d) :
    ‖A * d * star A - B * d * star B‖ ≤ 2 * ‖A * d - B * d‖ := by
  have hsd : star d = d := hd
  have he : A * d * star A - B * d * star B =
      (A * d - B * d) * star A + B * star (A * d - B * d) := by
    simp only [star_sub, star_mul, hsd]
    noncomm_ring
  rw [he, two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
  · rw [norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) hA
  · rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) hB

private theorem smul_sub_le_of_zero_right {a b : ℝ} {A B : Op x.H}
    (hb : b = 0) (hA : ‖A‖ ≤ ‖d‖) :
    ‖(a : ℂ) • A - (b : ℂ) • B‖ ≤ ‖a - b‖ * ‖d‖ := by
  rw [hb, Complex.ofReal_zero, zero_smul, sub_zero, sub_zero, norm_smul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)

section RangeBounds

variable {T R : ℝ≥0}
  (hTranslation : ∀ Y : Forty, triangle.ζ (gram Y) ≠ 0 →
    ∀ (a b : Space3) (v : x.H.E), ‖v‖ ≤ 1 →
      ‖x.F.charge.bounded (character c.hbar (0, a)) (x.F.boost (triangle.pose Y) (d v)) -
        x.F.charge.bounded (character c.hbar (0, b)) (x.F.boost (triangle.pose Y) (d v))‖ ≤
        (T : ℝ) * ‖a - b‖)
  (hRotation : ∀ X Y : Forty, triangle.ζ (gram X) ≠ 0 → triangle.ζ (gram Y) ≠ 0 →
    ∀ v : x.H.E, ‖v‖ ≤ 1 →
      ‖x.F.boost (triangle.pose X) (d v) - x.F.boost (triangle.pose Y) (d v)‖ ≤
        (R : ℝ) * ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖)

include hTranslation hRotation in
/-- On the range of the unit ball under `d`, moving at any scale `S` adds
the rotation and physical spatial translation bounds. -/
theorem moved_mul_sub_le (S : ℝ) {X Y : Forty}
    (hX : triangle.ζ (gram X) ≠ 0) (hY : triangle.ζ (gram Y) ≠ 0) :
    ‖moved x triangle S X * d - moved x triangle S Y * d‖ ≤
      (R : ℝ) * ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖ +
        (T : ℝ) * |S * c.length| * ‖X - Y‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let a (Z : Forty) : Space3 := (S * c.length) • Z 0
  let u (Z : Forty) : x.H.E := x.F.boost (triangle.pose Z) (d v)
  let tr (Z : Forty) := translation x (0, a Z)
  have ha : ‖a X - a Y‖ ≤ |S * c.length| * ‖X - Y‖ := by
    change ‖(S * c.length) • X 0 - (S * c.length) • Y 0‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (X - Y) 0) (abs_nonneg _)
  simp only [moved_eq]
  change ‖tr X (u X) - tr Y (u Y)‖ ≤ _
  calc
    _ ≤ ‖tr X (u X) - tr X (u Y)‖ + ‖tr X (u Y) - tr Y (u Y)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u X - u Y‖ + ‖tr X (u Y) - tr Y (u Y)‖ := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ _ := by
      apply add_le_add (hRotation X Y hX hY v hv.le)
      have ht : ‖tr X (u Y) - tr Y (u Y)‖ ≤ (T : ℝ) * ‖a X - a Y‖ := by
        dsimp only [tr]
        rw [translation_apply, translation_apply]
        exact hTranslation Y hY (a X) (a Y) v hv.le
      exact ht.trans ((mul_le_mul_of_nonneg_left ha T.coe_nonneg).trans_eq
        (mul_assoc _ _ _).symm)

include hTranslation hRotation in
/-- The moved self-adjoint dial has a global operator norm bound on every
position increment, including where the installed cutoff vanishes. -/
theorem dialAt_add_sub_le {Kcut Kpose : ℝ≥0}
    (hCut : LipschitzWith Kcut (fun X : Forty => triangle.ζ (gram X)))
    (hPose : LipschitzOnWith Kpose (boostMatrix ∘ triangle.pose)
      {X : Forty | triangle.ζ (gram X) ≠ 0})
    (j : ℕ) (hd : IsSelfAdjoint d) (X Y : Forty) :
    ‖dialAt x j d (X + Y) - dialAt x j d X‖ ≤
      ((Kcut : ℝ) * ‖d‖ + 2 * ((R : ℝ) * (Kpose : ℝ) +
        (T : ℝ) * |physicalS j * c.length|)) * ‖Y‖ := by
  let M := (R : ℝ) * (Kpose : ℝ) + (T : ℝ) * |physicalS j * c.length|
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L₀ := (Kcut : ℝ) * ‖d‖ + 2 * M
  have hXY (X Y : Forty) : ‖dialAt x j d X - dialAt x j d Y‖ ≤ L₀ * ‖X - Y‖ := by
    let ζ (Z : Forty) := triangle.ζ (gram Z)
    let W (Z : Forty) := moved x triangle (physicalS j) Z
    let C (Z : Forty) := W Z * d * star (W Z)
    have hW (Z : Forty) : ‖W Z‖ ≤ 1 := moved_norm_le _ _
    have hC (Z : Forty) : ‖C Z‖ ≤ ‖d‖ := conjugate_norm_le (hW Z)
    have hζ : ‖ζ X - ζ Y‖ ≤ (Kcut : ℝ) * ‖X - Y‖ := by
      simpa only [dist_eq_norm] using hCut.dist_le_mul X Y
    change ‖(ζ X : ℂ) • C X - (ζ Y : ℂ) • C Y‖ ≤ _
    have hcutTerm : ‖ζ X - ζ Y‖ * ‖d‖ ≤ (Kcut : ℝ) * ‖d‖ * ‖X - Y‖ :=
      (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)).trans_eq (by ring)
    have hcutTotal : ‖ζ X - ζ Y‖ * ‖d‖ ≤ L₀ * ‖X - Y‖ :=
      hcutTerm.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * M)) (norm_nonneg _))
    by_cases hY : ζ Y = 0
    · exact (smul_sub_le_of_zero_right hY (hC X)).trans hcutTotal
    by_cases hX : ζ X = 0
    · rw [norm_sub_rev]
      exact (smul_sub_le_of_zero_right hX (hC Y)).trans
        (by rwa [norm_sub_rev (ζ Y) (ζ X)])
    have hP : ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖ ≤
        (Kpose : ℝ) * ‖X - Y‖ := by
      simpa only [Function.comp_apply, dist_eq_norm] using hPose.dist_le_mul X hX Y hY
    have hMove : ‖W X * d - W Y * d‖ ≤ M * ‖X - Y‖ := by
      calc
        _ ≤ (R : ℝ) * ‖boostMatrix (triangle.pose X) - boostMatrix (triangle.pose Y)‖ +
              (T : ℝ) * |physicalS j * c.length| * ‖X - Y‖ :=
          moved_mul_sub_le hTranslation hRotation (physicalS j) hX hY
        _ ≤ (R : ℝ) * ((Kpose : ℝ) * ‖X - Y‖) +
              (T : ℝ) * |physicalS j * c.length| * ‖X - Y‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hP R.coe_nonneg) le_rfl
        _ = _ := by dsimp only [M]; ring
    have hChange : ‖C X - C Y‖ ≤ 2 * M * ‖X - Y‖ :=
      (conjugate_sub_le (hW X) (hW Y) hd).trans
        ((mul_le_mul_of_nonneg_left hMove (by norm_num)).trans_eq (mul_assoc _ _ _).symm)
    have hSplit : (ζ X : ℂ) • C X - (ζ Y : ℂ) • C Y =
        ((ζ X - ζ Y : ℝ) : ℂ) • C X + (ζ Y : ℂ) • (C X - C Y) := by
      rw [Complex.ofReal_sub, sub_smul, smul_sub]
      abel
    rw [hSplit]
    refine (norm_add_le _ _).trans ?_
    have hTerm₁ : ‖((ζ X - ζ Y : ℝ) : ℂ) • C X‖ ≤ (Kcut : ℝ) * ‖d‖ * ‖X - Y‖ := by
      rw [norm_smul, Complex.norm_real]
      exact (mul_le_mul_of_nonneg_left (hC X) (norm_nonneg _)).trans hcutTerm
    have hTerm₂ : ‖(ζ Y : ℂ) • (C X - C Y)‖ ≤ 2 * M * ‖X - Y‖ := by
      have hy := triangle.smooth.2 (gram Y)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hy.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hy.2).trans hChange
    exact (add_le_add hTerm₁ hTerm₂).trans_eq (by dsimp [L₀]; ring)
  simpa only [add_sub_cancel_left] using hXY (X + Y) X

include hTranslation hRotation in
/-- The position-increment form used by the signed flight difference estimate. -/
theorem exists_dialAt_lipschitz (j : ℕ) (hd : IsSelfAdjoint d) :
    ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ X Y : Forty,
      ‖dialAt x j d (X + Y) - dialAt x j d X‖ ≤ L₀ * ‖Y‖ := by
  obtain ⟨Kcut, hCut⟩ := cutoff_gram_lipschitz
  obtain ⟨Kpose, hPose⟩ := pose_matrix_lipschitzOn
  exact ⟨_, by positivity, dialAt_add_sub_le hTranslation hRotation hCut hPose j hd⟩

end RangeBounds

end QG.Scalar.Measurements.Laboratory
