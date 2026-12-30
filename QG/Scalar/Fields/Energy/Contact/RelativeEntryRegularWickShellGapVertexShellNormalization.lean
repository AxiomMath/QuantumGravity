import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexPlateauCoefficient
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Unit-frequency cosine coefficients and the physical translation Jacobian. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel

open private wickShell_modeFactor_pos
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellDerivativeNormalization

private theorem wickVertexShellModeFactor_scale {s : ℝ} (hs : 0 < s)
    (w : Fin 9 → ℝ) (hw : ∀ j, 0 < w j) (n : Fin 9 → ℕ) :
    relativeEntry_wickShell_modeFactor w n = (Real.sqrt s)^9 *
      relativeEntry_wickShell_modeFactor (fun j => s*w j) n := by
  unfold relativeEntry_wickShell_modeFactor
  have hProd : (∏ _ : Fin 9, Real.sqrt s) = (Real.sqrt s)^9 := by simp
  rw [← hProd, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [Real.sqrt_mul hs.le]
  field_simp [(Real.sqrt_pos.mpr hs).ne', (Real.sqrt_pos.mpr (hw j)).ne']

/-- The unit-frequency coefficient carries the square root of the
nine-dimensional chart Jacobian. -/
theorem wickVertexShellCoeff_scale {s : ℝ} (hs : 0 < s)
    (w : Fin 9 → ℝ) (hw : ∀ j, 0 < w j) (G : (Fin 9 → ℝ) → ℂ) (n : Fin 9 → ℕ) :
    relativeEntry_wickShell_normalizedCoeff (fun j => s*w j) G n =
      ((Real.sqrt s)^9 : ℝ) * relativeEntry_wickShell_normalizedCoeff w G n := by
  unfold relativeEntry_wickShell_normalizedCoeff
  rw [wickVertexShellModeFactor_scale hs w hw n]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne',
    Complex.ofReal_ne_zero.mpr (wickShell_modeFactor_pos _ (fun j => mul_pos hs (hw j)) n).ne']

/-- A unit-frequency translated row with the `s⁻¹` prefactor is the physical Fourier
integral with coefficient `√s * coeff_phys`. -/
theorem wickVertexShellRow_scale {s : ℝ} (hs : 0 < s)
    (w : Fin 9 → ℝ) (hw : ∀ j, 0 < w j) (G : (Fin 9 → ℝ) → ℂ) (n : Fin 9 → ℕ)
    (K : Space3 → ℂ) :
    ((s⁻¹ : ℝ) : ℂ) * relativeEntry_wickShell_normalizedCoeff (fun j => s*w j) G n *
      ((∫ b, K (s • b)) / ((2 * Real.pi)^3 : ℝ)) =
    (Real.sqrt s : ℂ) * relativeEntry_wickShell_normalizedCoeff w G n *
      ((∫ b, K b) / ((2 * Real.pi)^3 : ℝ)) := by
  have hDim : Module.finrank ℝ Space3 = 3 := finrank_euclideanSpace_fin
  have hJac := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure Space3) K
    (inv_nonneg.mpr hs.le)
  rw [inv_inv, hDim, Complex.real_smul] at hJac
  rw [wickVertexShellCoeff_scale hs w hw, hJac]
  have hpow : (Real.sqrt s)^9 = s^4 * Real.sqrt s := by
    rw [show 9 = 2*4+1 by decide, pow_add, pow_mul, Real.sq_sqrt hs.le, pow_one]
  rw [hpow]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

end QG.Scalar.Fields
