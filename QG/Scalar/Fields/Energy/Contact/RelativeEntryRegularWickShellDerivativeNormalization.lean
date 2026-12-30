import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Unit and physical cosine normalization, with the affine Jacobian. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Fields

open private wickShellCosine from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
open private wickShell_cosineProduct_norm_le from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct

/-- The positive cosine frequencies have squared unit-interval norm
one half. The constant mode already has norm one. -/
def relativeEntry_wickShellCosineNormal (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.sqrt 2

private theorem wickShell_one_le_normal (n : ℕ) :
    1 ≤ relativeEntry_wickShellCosineNormal n := by
  unfold relativeEntry_wickShellCosineNormal
  split
  · exact le_rfl
  · simp

private theorem wickShell_normal_le_sqrt_two (n : ℕ) :
    relativeEntry_wickShellCosineNormal n ≤ Real.sqrt 2 := by
  unfold relativeEntry_wickShellCosineNormal
  split
  · simp
  · exact le_rfl

theorem relativeEntry_wickShell_unitCosine_normalized (n : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (relativeEntry_wickShellCosineNormal n * Real.cos ((n : ℝ) * Real.pi * x))^2) = 1 := by
  by_cases hn : n = 0
  · subst n
    norm_num [relativeEntry_wickShellCosineNormal]
  · simp only [relativeEntry_wickShellCosineNormal, ite_eq_right hn, mul_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun s : ℝ => (Real.cos s)^2)
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn) Real.pi_ne_zero)]
    rw [mul_zero, mul_one, integral_cos_sq]
    simp [Real.sin_nat_mul_pi, smul_eq_mul, mul_div_assoc]
    field_simp [Nat.cast_ne_zero.mpr hn, Real.pi_ne_zero]

/-- The factor on a physical interval is the unit cosine normalization
divided by the square root of the interval length. -/
theorem relativeEntry_wickShell_physicalCosine_normalized
    (n : ℕ) (o w : ℝ) (hw : 0 < w) :
    (∫ x in o..o+w, (relativeEntry_wickShellCosineNormal n / Real.sqrt w *
      Real.cos ((n : ℝ) * Real.pi * ((x-o)/w)))^2) = 1 := by
  let g (x : ℝ) := (relativeEntry_wickShellCosineNormal n / Real.sqrt w *
    Real.cos ((n : ℝ) * Real.pi * ((x-o)/w)))^2
  change (∫ x in o..o+w, g x) = 1
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) g w o
  simp only [mul_zero, mul_one, add_zero, smul_eq_mul] at h
  rw [← h]
  have hArg (x : ℝ) : (o + w*x-o)/w = x := by field_simp; ring
  simp_rw [g, hArg, div_mul_eq_mul_div, div_pow]
  rw [Real.sq_sqrt hw.le, intervalIntegral.integral_div,
    relativeEntry_wickShell_unitCosine_normalized, mul_one_div_cancel hw.ne']

/-- Product of the physical mode normalization factors. The argument of
the cosine stays in dimensionless chart coordinates. -/
def relativeEntry_wickShell_modeFactor {d : ℕ} (w : Fin d → ℝ) (n : Fin d → ℕ) : ℝ :=
  ∏ j, relativeEntry_wickShellCosineNormal (n j) / Real.sqrt (w j)

private theorem wickShell_modeFactor_pos {d : ℕ}
    (w : Fin d → ℝ) (hw : ∀ j, 0 < w j) (n : Fin d → ℕ) :
    0 < relativeEntry_wickShell_modeFactor w n := by
  unfold relativeEntry_wickShell_modeFactor
  exact Finset.prod_pos fun j _ =>
    div_pos (zero_lt_one.trans_le (wickShell_one_le_normal (n j))) (Real.sqrt_pos.mpr (hw j))

/-- The physical mode on the affine patch, evaluated in the unit chart. -/
def relativeEntry_wickShell_normalizedMode {d : ℕ} (w : Fin d → ℝ) (n : Fin d → ℕ)
    (x : Fin d → ℝ) : ℂ :=
  (relativeEntry_wickShell_modeFactor w n : ℂ) * ∏ j, wickShellCosine (n j) (x j)

/-- The normalized-mode coefficient includes the inverse mode factor.
This is exactly the coefficient that multiplies the physical modes in
the already checked cosine series. -/
def relativeEntry_wickShell_normalizedCoeff {d : ℕ}
    (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  relativeEntry_wickShellCubeCoeff f n / (relativeEntry_wickShell_modeFactor w n : ℂ)

theorem relativeEntry_wickShell_normalizedTerm {d : ℕ}
    (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    (f : (Fin d → ℝ) → ℂ) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    relativeEntry_wickShell_normalizedCoeff w f n * relativeEntry_wickShell_normalizedMode w n x =
      relativeEntry_wickShellCubeCoeff f n * ∏ j, wickShellCosine (n j) (x j) := by
  unfold relativeEntry_wickShell_normalizedCoeff relativeEntry_wickShell_normalizedMode
  rw [← mul_assoc, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (wickShell_modeFactor_pos w hw n).ne')]

theorem relativeEntry_wickShell_normalizedMode_sup {d : ℕ}
    (w : Fin d → ℝ) (hw : ∀ j, 0 < w j) (n : Fin d → ℕ) (x : Fin d → ℝ) :
    ‖relativeEntry_wickShell_normalizedMode w n x‖ ≤
      ∏ j, Real.sqrt 2 / Real.sqrt (w j) := by
  rw [relativeEntry_wickShell_normalizedMode, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (wickShell_modeFactor_pos w hw n).le]
  refine (mul_le_of_le_one_right (wickShell_modeFactor_pos w hw n).le
    (wickShell_cosineProduct_norm_le n x)).trans ?_
  unfold relativeEntry_wickShell_modeFactor
  exact Finset.prod_le_prod₀
    (fun j _ => div_nonneg (zero_le_one.trans (wickShell_one_le_normal (n j))) (Real.sqrt_nonneg _))
    (fun j _ => div_le_div_of_nonneg_right (wickShell_normal_le_sqrt_two _) (Real.sqrt_nonneg _))

/-- The normalized expansion coefficient costs at most the square root
of the physical cube volume. This price is separate from the outer
mode suprema used in the physical operator bound. -/
theorem relativeEntry_wickShell_normalizedCoeff_bound {d : ℕ}
    (w : Fin d → ℝ) (hw : ∀ j, 0 < w j)
    (f : (Fin d → ℝ) → ℂ) (n : Fin d → ℕ) :
    ‖relativeEntry_wickShell_normalizedCoeff w f n‖ ≤
      ‖relativeEntry_wickShellCubeCoeff f n‖ * ∏ j, Real.sqrt (w j) := by
  let V : ℝ := ∏ j, Real.sqrt (w j)
  have hV : 0 < V := Finset.prod_pos (fun j _ => Real.sqrt_pos.mpr (hw j))
  have hVmin : V⁻¹ ≤ relativeEntry_wickShell_modeFactor w n := by
    unfold V relativeEntry_wickShell_modeFactor
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun j _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (fun j _ => ?_)
    rw [← one_div]
    exact div_le_div_of_nonneg_right (wickShell_one_le_normal _) (Real.sqrt_nonneg _)
  rw [relativeEntry_wickShell_normalizedCoeff, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (wickShell_modeFactor_pos w hw n).le, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change (relativeEntry_wickShell_modeFactor w n)⁻¹ ≤ V
  rwa [← inv_inv V, inv_le_inv₀ (wickShell_modeFactor_pos w hw n) (inv_pos.mpr hV)]

end QG.Scalar.Fields
