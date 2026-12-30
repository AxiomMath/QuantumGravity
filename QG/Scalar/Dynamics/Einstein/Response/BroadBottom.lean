import QG.Scalar.Fields.Probes.Moments.ResponseLowInterior

/-! Passing from a fitted scalar response to the canonical vector residual. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Recognition

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- On a single column, the scalar divided remainder and the three fitted
errors control the canonical residual at either sign of the strength. -/
theorem response_broad_bottom (w : Field x) (e : Canonical.Background x)
    (s : TestsAtMarks) (D : ℝ → x.H.E → x.H.E) {L b B : ℝ}
    (v : x.H.E) (hb : b ≠ 0) (hB : 1 ≤ B) (hStrength : |b|⁻¹ ≤ Real.sqrt B)
    (a a₀ d : ℂ) {E δ : ℝ} (_hE : 0 ≤ E)
    (hValue : ‖quantumResponse w s L b v - a • v‖ ≤ E * ‖v‖)
    (hZero : ‖quantumResponse w s L 0 v - a₀ • v‖ ≤ E * ‖v‖)
    (hSlope : ‖D L v - d • v‖ ≤ E * ‖v‖)
    (hScalar : ‖((b^2)⁻¹ : ℝ) • (a - a₀ - b • d) -
      iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2‖ ≤ δ) :
    ‖Canonical.residual w e s D L b v‖ ≤ (δ + 3*B*E) * ‖v‖ := by
  let α : ℝ := (b^2)⁻¹
  let β : ℝ := b⁻¹
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let q := α • (a - a₀ - b • d) - k
  let r₁ := quantumResponse w s L b v - a • v
  let r₀ := quantumResponse w s L 0 v - a₀ • v
  let rD := D L v - d • v
  have hα : ‖α‖ ≤ B := by
    rw [Real.norm_of_nonneg (by dsimp only [α]; positivity)]
    change (b^2)⁻¹ ≤ B
    rw [← sq_abs b, ← inv_pow, ← Real.sq_sqrt (zero_le_one.trans hB)]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg _)) hStrength 2
  have hβ : ‖β‖ ≤ B := by
    change ‖b⁻¹‖ ≤ B
    rw [Real.norm_eq_abs, abs_inv]
    exact hStrength.trans (Real.sqrt_le_self_iff.mpr (.inr hB))
  have hInv : α * b = β := by
    dsimp only [α, β]
    field_simp
  have hFit :
      q • v = α • (a • v - a₀ • v) - β • (d • v) - k • v := by
    dsimp only [q]
    rw [sub_smul, smul_assoc, sub_smul, sub_smul, smul_assoc, smul_sub, smul_smul, hInv]
  have hExpand : Canonical.residual w e s D L b v = α • (r₁ - r₀) - β • rD + q • v := by
    change α • (quantumResponse w s L b v - quantumResponse w s L 0 v - b • D L v) - k • v = _
    rw [hFit, smul_sub, smul_smul, hInv]
    dsimp only [r₁, r₀, rD]
    simp only [smul_sub]
    abel
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rw [hExpand]
  calc
    _ ≤ (‖α • (r₁ - r₀)‖ + ‖β • rD‖) + ‖q • v‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ B * (E * ‖v‖ + E * ‖v‖) + B * (E * ‖v‖) + δ * ‖v‖ := by
      rw [norm_smul, norm_smul, norm_smul]
      exact add_le_add (add_le_add
        (mul_le_mul hα ((norm_sub_le r₁ r₀).trans (add_le_add hValue hZero)) (norm_nonneg _) hB₀)
        (mul_le_mul hβ hSlope (norm_nonneg _) hB₀))
        (mul_le_mul_of_nonneg_right hScalar (norm_nonneg v))
    _ = _ := by ring

end QG.Scalar.Fields
