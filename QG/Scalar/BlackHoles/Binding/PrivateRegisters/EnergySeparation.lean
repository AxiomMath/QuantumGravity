import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! The bounded restriction estimate in Volume V, Energy separation (`sp:V:gap`). Affine
functions of the two restricted operators give the same constant as integrating their
semigroups. -/

noncomputable section

open Set ContinuousLinearMap

namespace QG.Scalar.Binding

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem norm_sub_spectral_lower (A : F →L[ℂ] F) (hA : IsSelfAdjoint A)
    {a upper : ℝ} (ha : spectrum ℝ A ⊆ Ici a) (hUpper : ‖A‖ ≤ upper) (haUpper : a ≤ upper) :
    ‖upper • (1 : F →L[ℂ] F) - A‖ ≤ upper - a := by
  have hcalc : cfc (fun z : ℝ => upper - z) A = upper • (1 : F →L[ℂ] F) - A := by
    rw [cfc_sub (fun _ => upper) (fun z => z), cfc_const upper A hA, cfc_id' ℝ A hA,
      Algebra.algebraMap_eq_smul_one]
  rw [← hcalc]
  apply norm_cfc_le (sub_nonneg.mpr haUpper)
  intro z hz
  have hzUpper : z ≤ upper := (le_abs_self z).trans
    ((IsometricContinuousFunctionalCalculus.norm_spectrum_le A hz hA).trans hUpper)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hzUpper)]
  exact sub_le_sub_left (ha hz) upper

private theorem norm_sub_spectral_upper (B : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    {b lower : ℝ} (hb : spectrum ℝ B ⊆ Iic b) (hLower : lower ≤ -‖B‖) (hLowerb : lower ≤ b) :
    ‖B - lower • (1 : E →L[ℂ] E)‖ ≤ b - lower := by
  have hcalc : cfc (fun z : ℝ => z - lower) B = B - lower • (1 : E →L[ℂ] E) := by
    rw [cfc_sub (fun z => z) (fun _ => lower), cfc_id' ℝ B hB, cfc_const lower B hB,
      Algebra.algebraMap_eq_smul_one]
  rw [← hcalc]
  apply norm_cfc_le (sub_nonneg.mpr hLowerb)
  intro z hz
  have hLowerz : lower ≤ z := hLower.trans (neg_le.mp
    ((neg_le_abs z).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le B hz hB)))
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hLowerz)]
  exact sub_le_sub_right (hb hz) lower

/-- For two ordered bounded self-adjoint restrictions, their Sylvester
defect controls the intertwiner with the exact reciprocal spectral gap. -/
theorem energy_separation (A : F →L[ℂ] F) (B : E →L[ℂ] E) (J : E →L[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {a b g : ℝ}
    (hlo : spectrum ℝ A ⊆ Ici a) (hhi : spectrum ℝ B ⊆ Iic b)
    (hg : 0 < g) (hgap : b + g ≤ a) :
    ‖J‖ ≤ ‖A.comp J - J.comp B‖ / g := by
  let upper := max a ‖A‖
  let lower := min b (-‖B‖)
  let X := upper • (1 : F →L[ℂ] F) - A
  let Y := B - lower • (1 : E →L[ℂ] E)
  let D := A.comp J - J.comp B
  have hUpper : a ≤ upper := le_max_left _ _
  have hLower : lower ≤ b := min_le_left _ _
  have hspan : 0 ≤ upper - lower := by linarith only [hUpper, hLower, hg, hgap]
  have hX : ‖X‖ ≤ upper - a := norm_sub_spectral_lower A hA hlo (le_max_right _ _) hUpper
  have hY : ‖Y‖ ≤ b - lower := norm_sub_spectral_upper B hB hhi (min_le_right _ _) hLower
  have hsum : (upper - lower) • J = D + (X.comp J + J.comp Y) := by
    ext v
    simp only [D, X, Y, smul_apply, add_apply, sub_apply, comp_apply, one_apply_eq_self,
      map_sub, map_smul_of_tower, sub_smul]
    abel
  have hXJ : ‖X.comp J‖ ≤ (upper - a) * ‖J‖ :=
    (X.opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  have hJY : ‖J.comp Y‖ ≤ (b - lower) * ‖J‖ :=
    (J.opNorm_comp_le Y).trans (by
      simpa only [mul_comm] using (mul_le_mul_of_nonneg_left hY (norm_nonneg J)))
  have hbound : (upper - lower) * ‖J‖ ≤ ‖D‖ + ((upper - a) * ‖J‖ + (b - lower) * ‖J‖) := by
    rw [← Real.norm_of_nonneg hspan, ← norm_smul, hsum]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add hXJ hJY)))
  apply (le_div_iff₀ hg).2
  change ‖J‖ * g ≤ ‖D‖
  have hgapJ := mul_le_mul_of_nonneg_right hgap (norm_nonneg J)
  nlinarith only [hbound, hgapJ]

/-- The same estimate when the left restriction has the lower spectrum. -/
theorem energy_separation_reverse (A : F →L[ℂ] F) (B : E →L[ℂ] E) (J : E →L[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {a b g : ℝ}
    (hlo : spectrum ℝ B ⊆ Ici a) (hhi : spectrum ℝ A ⊆ Iic b)
    (hg : 0 < g) (hgap : b + g ≤ a) :
    ‖J‖ ≤ ‖A.comp J - J.comp B‖ / g := by
  have h := energy_separation B A J.adjoint hB hA hlo hhi hg hgap
  have he : B.comp J.adjoint - J.adjoint.comp A = -(A.comp J - J.comp B).adjoint := by
    rw [map_sub, adjoint_comp, adjoint_comp]
    rw [show A.adjoint = A from hA, show B.adjoint = B from hB, neg_sub]
  simpa only [he, norm_neg, LinearIsometryEquiv.norm_map] using h

/-- Operator inequalities supply the one-sided spectral bounds on the
restrictions, in the Loewner order. -/
theorem energy_separation_of_order (A : F →L[ℂ] F) (B : E →L[ℂ] E) (J : E →L[ℂ] F)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) {a b g : ℝ}
    (hlo : a • (1 : F →L[ℂ] F) ≤ A) (hhi : B ≤ b • (1 : E →L[ℂ] E))
    (hg : 0 < g) (hgap : b + g ≤ a) :
    ‖J‖ ≤ ‖A.comp J - J.comp B‖ / g := by
  rw [← Algebra.algebraMap_eq_smul_one] at hlo hhi
  exact energy_separation A B J hA hB ((algebraMap_le_iff_le_spectrum hA).mp hlo)
    ((le_algebraMap_iff_spectrum_le hB).mp hhi) hg hgap

end QG.Scalar.Binding
