import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedFlow
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit

/-! Dividing the projected undivided equation incurs exactly the mass
convolution of the removed acceleration tail. -/

noncomputable section
open MeasureTheory QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem cylinderTimeBlock_inverse_undivided_sub_cut (n : ℕ) (a : CylinderL1) (ha : ‖a‖ < 1)
    (f : CylinderL2) :
    let P := cylinderCut n
    let B := cylinderTimeBlock n a
    let C := cylinderConvolution a
    Ring.inverse B (P (f + C f)) - P f = Ring.inverse B (P (C (f - P f))) := by
  let P := cylinderCut n
  let B := cylinderTimeBlock n a
  let C := cylinderConvolution a
  have hB : IsUnit B := cylinderTimeBlock_isUnit n a ha
  have hInv : Ring.inverse B (B (P f)) = P f :=
    congrArg (fun A : CylinderL2 →L[ℂ] CylinderL2 => A (P f)) (Ring.inverse_mul_cancel _ hB)
  have hCut : B (P f) = P f + P (C (P f)) := by
    simp only [B, P, C, cylinderTimeBlock_apply, cylinderCut_idem]
  calc
    Ring.inverse B (P (f + C f)) - P f =
        Ring.inverse B (P (f + C f) - B (P f)) := by rw [map_sub, hInv]
    _ = Ring.inverse B (P (C (f - P f))) := by
      rw [hCut, P.map_add, C.map_sub, P.map_sub, add_sub_add_left_eq_sub]

/-- The division defect only costs the unprojected tail of the acceleration.
All operator constants are uniform in the cutoff. -/
theorem norm_cylinderTimeBlock_inverse_undivided_sub_cut_le (n : ℕ) (a : CylinderL1)
    (ha : ‖a‖ ≤ 1 / 2) (f : CylinderL2) :
    let P := cylinderCut n
    let C := cylinderConvolution a
    ‖Ring.inverse (cylinderTimeBlock n a) (P (f + C f)) - P f‖ ≤
      2 * ‖a‖ * ‖f - P f‖ := by
  dsimp only
  rw [cylinderTimeBlock_inverse_undivided_sub_cut n a (ha.trans_lt (by norm_num))]
  let P := cylinderCut n
  let C := cylinderConvolution a
  let B := Ring.inverse (cylinderTimeBlock n a)
  let d := f - P f
  have hP : ‖P (C d)‖ ≤ ‖C d‖ :=
    ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg _))).trans_eq
      (one_mul _)
  have hC : ‖C d‖ ≤ ‖a‖ * ‖d‖ :=
    (C.le_opNorm _).trans (mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le a) (norm_nonneg _))
  calc
    ‖B (P (C d))‖ ≤ 2 * ‖P (C d)‖ :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right (cylinderTimeBlock_inverse_norm n a ha) (norm_nonneg _))
    _ ≤ 2 * (‖a‖ * ‖d‖) :=
      mul_le_mul_of_nonneg_left (hP.trans hC) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

theorem norm_cylinderCompressed_acceleration_defect_le {c : QG.ScalarModel.Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s n : ℕ) (Q : ℝ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (hM : ‖cylinderMassSource M s (configurationSources s n a u)‖ ≤ 1 / 2) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    ‖cylinderCompressedField P M s n Q a u (.inr (0, j)) - cylinderCut n f‖ ≤
      2 * ‖cylinderMassSource M s (configurationSources s n a u)‖ * ‖f - cylinderCut n f‖ :=
  norm_cylinderTimeBlock_inverse_undivided_sub_cut_le n _ hM _

/-- At ordinary order (2m), the compression defect has the same decay
as the discarded high-frequency acceleration tail. -/
theorem enorm_cylinderTimeBlock_inverse_undivided_sub_cut_le (n m : ℕ) (a : CylinderL1)
    (ha : ‖a‖ ≤ 1 / 2) (f : CylinderL2) :
    let P := cylinderCut n
    let C := cylinderConvolution a
    ‖Ring.inverse (cylinderTimeBlock n a) (P (f + C f)) - P f‖ₑ ≤
      ENNReal.ofReal (((1 + (n : ℝ) ^ 2) ^ m)⁻¹) *
        eLpNorm (cylinderWeightedMode m (fun l k => f (l, k))) 2 phaseFrequencyMeasure := by
  have h₁ := norm_cylinderTimeBlock_inverse_undivided_sub_cut_le n a ha f
  have h₂ : 2 * ‖a‖ * ‖f - cylinderCut n f‖ ≤ ‖f - cylinderCut n f‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have he := ENNReal.ofReal_le_ofReal (h₁.trans h₂)
  simp only [ofReal_norm] at he
  refine he.trans ?_
  rw [← enorm_neg, neg_sub, Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
  exact eLpNorm_cylinderCut_sub_le n m f

end QG.Scalar.Geometry.AuxiliaryPrice
