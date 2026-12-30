import QG.Canonical.AppliedStress
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! The positive metric frame used by the resolved stress split rows. -/

noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The inverse of the positive square root of the spatial metric. -/
def labSplitFrame (h : Mat3) : Mat3 := (CFC.sqrt h)⁻¹

/-- The frame is positive definite and turns the spatial metric into the identity. -/
theorem labSplit_frame {h : Mat3} (hh : h.PosDef) :
    (labSplitFrame h).PosDef ∧ labSplitFrame h * h * (labSplitFrame h).transpose = 1 := by
  let Q := CFC.sqrt h
  have hQpsd : Q.PosSemidef := (CFC.sqrt_nonneg h).posSemidef
  have hQunit : IsUnit Q := (CFC.isUnit_sqrt_iff h hh.posSemidef.nonneg).mpr hh.isUnit
  have hQdef : Q.PosDef := hQpsd.posDef_iff_isUnit.mpr hQunit
  have hQt : Q.transpose = Q := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQpsd.isHermitian.eq
  have hQsq : Q * Q = h := CFC.sqrt_mul_sqrt_self h hh.posSemidef.nonneg
  have hdet : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQunit
  refine ⟨hQdef.inv, ?_⟩
  change Q⁻¹ * h * (Q⁻¹).transpose = 1
  rw [Matrix.transpose_nonsing_inv, hQt, ← hQsq]
  calc
    _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by noncomm_ring
    _ = 1 := by rw [Q.nonsing_inv_mul hdet, Q.mul_nonsing_inv hdet, mul_one]

/-- The frame depends continuously on the positive-definite metric in the matrix topology. -/
theorem labSplitFrame_continuousOn :
    ContinuousOn labSplitFrame {h : Mat3 | h.PosDef} := by
  intro h hh
  have hroot : ContinuousWithinAt (CFC.sqrt : Mat3 → Mat3) {k : Mat3 | k.PosDef} h :=
    ((CFC.continuousOn_sqrt (A := Mat3)).continuousWithinAt hh.posSemidef.nonneg).mono
      (fun _ hk => hk.posSemidef.nonneg)
  have hunit := (CFC.isUnit_sqrt_iff h hh.posSemidef.nonneg).mpr hh.isUnit
  have hdet : (CFC.sqrt h).det ≠ 0 := ((CFC.sqrt h).isUnit_iff_isUnit_det.mp hunit).ne_zero
  have hinv : ContinuousAt (fun k : Mat3 => k⁻¹) (CFC.sqrt h) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet)
  exact hinv.comp_continuousWithinAt hroot

end QG.Scalar.Fields
