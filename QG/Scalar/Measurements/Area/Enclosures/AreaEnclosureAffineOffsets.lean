import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Positive affine changes of the compact offset interval retain the
original chiral normalization and real structure. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Laboratory

open private enclosurePhase from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCompactFourier

/-- The entire compact transform on a positive affine image of the
offset interval has the exact Lebesgue Jacobian and translation phase. -/
theorem areaEnclosureCompactFourier_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (h : ℝ) (q : ℝ → E) (z : ℂ) :
    areaEnclosureCompactFourier (r*a+h) (r*b+h) (fun s => q ((s-h)/r)) z =
      ((r : ℂ) * Complex.exp (enclosurePhase h * z)) •
        areaEnclosureCompactFourier a b q ((r : ℂ)*z) := by
  let F (s : ℝ) := Complex.exp (enclosurePhase s * z) • q ((s-h)/r)
  have hEnds : r*a+h ≤ r*b+h := by
    linarith [mul_le_mul_of_nonneg_left hab hr.le]
  unfold areaEnclosureCompactFourier
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hEnds, ← intervalIntegral.integral_of_le hab]
  change (Real.sqrt (2*Real.pi))⁻¹ • (∫ s in r*a+h..r*b+h, F s) =
    _ • (Real.sqrt (2*Real.pi))⁻¹ • _
  rw [← intervalIntegral.smul_integral_comp_mul_add F r h]
  have hEq (s : ℝ) :
      F (r*s+h) =
        Complex.exp (enclosurePhase h*z) •
          (Complex.exp (enclosurePhase s*((r : ℂ)*z)) • q s) := by
    have hs : (r*s+h-h)/r = s := by field_simp; ring
    dsimp [F]
    rw [hs, smul_smul, ← Complex.exp_add]
    congr 2
    simp only [enclosurePhase, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  simp_rw [hEq, intervalIntegral.integral_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  ac_rfl

end QG.Scalar.Laboratory
