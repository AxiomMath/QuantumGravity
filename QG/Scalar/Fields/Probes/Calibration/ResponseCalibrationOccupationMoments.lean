import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationGaussianMoments
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationSupport

/-! The Gaussian radial moment for the same normalized occupation
coordinates used by the physical finite-mode columns. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open QG.ScalarModel QG.Scalar.Microscopic
open private occupationCoefficient occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private gaussianMonomial gaussianProduct gaussianMass from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationGaussianMoments

section Occupations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm squared of a selected coherent coordinate vector, in the
same complex product Lebesgue coordinates used by the native Gaussian. -/
def responseCalibrationRadiusSq (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

/-- The selected part of the unit coherent vector in the physical
finite-mode occupation basis of Theorem 2. -/
def responseCalibrationCoherentCoeff (a : ι → ℕ) (z : ι → ℂ) : ℂ :=
  (Real.exp (-(responseCalibrationRadiusSq z) / 2) : ℂ) *
    ∏ i, occupationCoefficient (z i) (a i)

/-- The chosen coefficients agree with the actual physical occupation
coordinates on the finite orthonormal list. -/
theorem responseCalibration_coherentCoeff_physical {d : ℕ}
    (a : Fin d → ℕ) (z : Fin d → ℂ) :
    responseCalibrationCoherentCoeff a z =
      (Real.exp (-(responseCalibrationRadiusSq z) / 2) : ℂ) *
        visitOccupationCoefficient z (Finsupp.equivFunOnFinite.symm a) := by
  rw [responseCalibrationCoherentCoeff, visitOccupationCoefficient, occupationProduct,
    Finsupp.prod_fintype]
  · rfl
  · intro i
    simp [occupationCoefficient]

private def calibrationFactorialRoot (a : ι → ℕ) : ℂ :=
  ∏ i, (Real.sqrt ((a i).factorial : ℝ) : ℂ)

omit [DecidableEq ι] in
private theorem calibrationFactorialRoot_sq (a : ι → ℕ) :
    calibrationFactorialRoot a * calibrationFactorialRoot a = ∏ i, ((a i).factorial : ℂ) := by
  rw [calibrationFactorialRoot, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [DecidableEq ι] in
private theorem calibrationFactorialProduct_ne_zero (a : ι → ℕ) :
    (∏ i, ((a i).factorial : ℂ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

omit [DecidableEq ι] in
private theorem calibration_coherent_entry (a b : ι → ℕ) (l : ℕ) (z : ι → ℂ) :
    (responseCalibrationRadiusSq z ^ l : ℝ) *
        conj (responseCalibrationCoherentCoeff a z) * responseCalibrationCoherentCoeff b z =
      gaussianProduct a b l z / (calibrationFactorialRoot a * calibrationFactorialRoot b) := by
  let r := responseCalibrationRadiusSq z
  have hExp : (Real.exp (-r / 2) : ℂ) * (Real.exp (-r / 2) : ℂ) =
      (Real.exp (-r) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hProd (a : ι → ℕ) :
      ∏ i, occupationCoefficient (z i) (a i) = (∏ i, z i ^ a i) / calibrationFactorialRoot a := by
    simp only [occupationCoefficient, calibrationFactorialRoot, Finset.prod_div_distrib]
  simp only [responseCalibrationCoherentCoeff, hProd, map_mul, map_div₀, map_pow,
    map_prod, Complex.conj_ofReal, calibrationFactorialRoot, gaussianProduct,
    gaussianMonomial, Finset.prod_mul_distrib]
  have hSplit :
      (∏ i, (Real.exp (-‖z i‖ ^ 2) : ℂ)) = (Real.exp (-r) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    simp [r, responseCalibrationRadiusSq, Finset.sum_neg_distrib]
  rw [hSplit]
  have hRad : (∑ i, (‖z i‖ ^ 2 : ℝ) : ℂ) = (r : ℂ) := by
    push_cast [r, responseCalibrationRadiusSq]
    rfl
  rw [hRad, Complex.ofReal_pow, ← hExp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Matrix entries for the exact radial weight on the selected occupation columns. The
Lebesgue factor π to the selected dimension is the normalization in the coherent
resolution. -/
theorem responseCalibration_coherent_radial_moment (a b : ι → ℕ) (l : ℕ) :
    let entry (z : ι → ℂ) : ℂ := (responseCalibrationRadiusSq z ^ l : ℝ) *
      conj (responseCalibrationCoherentCoeff a z) * responseCalibrationCoherentCoeff b z
    Integrable entry ∧
      (∫ z, entry z) = if a = b then
        (Real.pi : ℂ) ^ Fintype.card ι * (((∑ i, a i) + Fintype.card ι).ascFactorial l : ℂ)
      else 0 := by
  intro entry
  have he : entry = fun z => gaussianProduct a b l z /
      (calibrationFactorialRoot a * calibrationFactorialRoot b) :=
    funext (calibration_coherent_entry a b l)
  rw [he, integral_div, (responseCalibration_gaussianProduct a b l).2]
  refine ⟨(responseCalibration_gaussianProduct a b l).1.div_const _, ?_⟩
  by_cases h : a = b
  · subst b
    simp only [ite_true, calibrationFactorialRoot_sq, gaussianMass, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
    rw [mul_right_comm, mul_div_cancel_right₀ _ (calibrationFactorialProduct_ne_zero a)]
  · simp [h]

end Occupations

end QG.Scalar.Fields
