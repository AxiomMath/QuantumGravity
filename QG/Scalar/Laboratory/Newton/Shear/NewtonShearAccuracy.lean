import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.CutCompact
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.ScaleInterpolation

/-! Terminal order-six accuracy from the low-order energy comparison. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry (lower_X xNorm_eq_of_ae xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order x_sub xNorm_sub_le_add)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private pair_xWeight_square from QG.Scalar.Geometry.Flow.ScaleInterpolation

set_option autoImplicit false

/-- A fixed order-67 ceiling makes order-six accuracy uniform in the
terminal amplitude once the order-two error is sufficiently small. -/
theorem newton_shear_accuracy (c : Constants) {target : Amp} (ht : X 67 target)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ {Y : Amp}, X 67 Y → xNorm 67 Y ≤ B →
      xNorm 2 (toEnergy c (toAmp c Y) - target) ≤ ε → xNorm 6 (Y - target) ≤ η := by
  let C := B + xNorm 67 target + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (add_nonneg hB (xNorm_nonneg _ _)) zero_lt_one
  refine ⟨η ^ 2 / C, div_pos (sq_pos_of_pos hη) hC, ?_⟩
  intro Y hY hSize hNear
  let z := Y - target
  have hEq : toEnergy c (toAmp c Y) - target =ᵐ[volume] z :=
    (toEnergy_toAmp c Y).sub EventuallyEq.rfl
  have hNear' : xNorm 2 z ≤ η ^ 2 / C := by
    simpa only [xNorm_eq_of_ae 2 hEq] using hNear
  have hz : X 67 z := x_sub hY ht
  have hLow := amplitude_norm_of_order (lower_X (by decide : 2 ≤ 67) hz).1
  have hSix := (lower_X (by decide : 6 ≤ 67) hz).1
  have hTwelve := lower_X (by decide : 12 ≤ 67) hz
  have hHigh : xNorm 12 z ≤ C :=
    hTwelve.2.trans ((xNorm_sub_le_add hY ht).trans
      ((add_le_add hSize le_rfl).trans (le_add_of_nonneg_right zero_le_one)))
  have hSquare : xNorm 6 z ^ 2 ≤ normAmp z * xNorm 12 z := by
    have hCS := (Complex.abs_re_le_norm _).trans (pair_bound hTwelve.1 hLow.1)
    have hPair : pairAmp (xWeight 6 z) (xWeight 6 z) = pairAmp (xWeight 12 z) z :=
      pair_xWeight_square 6 z
    rw [← hPair, pair_norm_sq hSix, ← Complex.ofReal_pow, Complex.ofReal_re,
      abs_of_nonneg (sq_nonneg _), mul_comm] at hCS
    exact hCS
  refine (sq_le_sq₀ (xNorm_nonneg 6 z) hη.le).mp ?_
  calc
    _ ≤ normAmp z * xNorm 12 z := hSquare
    _ ≤ (η ^ 2 / C) * C :=
      mul_le_mul (hLow.2.trans hNear') hHigh (xNorm_nonneg 12 z) (div_nonneg (sq_nonneg _) hC.le)
    _ = η ^ 2 := div_mul_cancel₀ _ hC.ne'

end QG.Scalar.Laboratory
