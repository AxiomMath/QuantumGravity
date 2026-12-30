import QG.Scalar.Laboratory.Controls.StockState
import QG.Recognition.Amplification

/-! The same remainder operator on every occupation column. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Recognition
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

set_option autoImplicit false

variable {H : Hilbert} {α : Type}

/-- Apply the remainder operator coordinatewise in the complete column decomposition. -/
def workingSpectator (D : Columns H α) (L₀ : Op D.rem) : Op H :=
  let U := (columnsHilbertSum D).linearIsometryEquiv
  U.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((amplify α L₀).comp U.toLinearIsometry.toContinuousLinearMap)

theorem workingSpectator_norm_le (D : Columns H α) (L₀ : Op D.rem) :
    ‖workingSpectator D L₀‖ ≤ ‖L₀‖ := by
  let U := (columnsHilbertSum D).linearIsometryEquiv
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖U.symm (amplify α L₀ (U u))‖ ≤ ‖L₀‖ * ‖u‖
  rw [U.symm.norm_map, ← U.norm_map u]
  exact (amplify α L₀).le_of_opNorm_le (amplifyBound α L₀) (U u)

theorem workingSpectator_apply (D : Columns H α) (L₀ : Op D.rem) (b : α) (v : D.rem.E) :
    workingSpectator D L₀ (D.V b v) = D.V b (L₀ v) := by
  classical
  let U := (columnsHilbertSum D).linearIsometryEquiv
  have hColumn (u : D.rem.E) : U (D.V b u) = lp.single 2 b u := by
    apply U.symm.injective
    rw [U.symm_apply_apply, (columnsHilbertSum D).linearIsometryEquiv_symm_apply_single]
  have hAmplify : amplify α L₀ (lp.single 2 b v) = lp.single 2 b (L₀ v) := by
    apply lp.ext
    funext k
    rw [amplifyApply]
    by_cases h : k = b
    · subst k
      simp [lp.single_apply]
    · simp [lp.single_apply, h]
  apply U.injective
  change U (U.symm (amplify α L₀ (U (D.V b v)))) = U (D.V b (L₀ v))
  rw [U.apply_symm_apply, hColumn, hColumn, hAmplify]

end QG.Scalar.Measurements.Laboratory
