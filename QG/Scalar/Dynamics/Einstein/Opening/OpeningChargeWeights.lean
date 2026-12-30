import QG.Scalar.Dynamics.Einstein.Opening.OpeningNearLip

/-! Use the cap for the derivative of the logarithmic profile,
and the square frequency for the second profile. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields
open private near_charge_budget from QG.Scalar.Dynamics.Einstein.Opening.OpeningNearLip
open private labelWeight_nonneg weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private normAmp_smul_eq weighted_amp_smul from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096

theorem opening_charge_weights (c : Constants) (L B t : ℝ)
    {f : Amp} (hf : Amplitude f) (hw : ∀ m, Amplitude (weightAmp (labelWeight m) f)) :
    let g := Complex.I • weightAmp (newtonChargeWeight c L B t) f
    Amplitude g ∧ ∀ m, Amplitude (weightAmp (labelWeight m) g) ∧
      normAmp (weightAmp (labelWeight m) g) ≤ (L*t)^2 * normAmp (weightAmp (labelWeight m) f) ∧
      normAmp (weightAmp (labelWeight m) g) ≤
        c.length^2 * normAmp (weightAmp (labelWeight (m+2)) f) := by
  let W := newtonChargeWeight c L B t
  refine ⟨amplitude_smul _ (near_charge_budget c L B t hf).1,?_⟩
  intro m
  have he : weightAmp (labelWeight m) (Complex.I • weightAmp W f) =
      Complex.I • weightAmp W (weightAmp (labelWeight m) f) := by
    rw [weighted_amp_smul]
    congr 1
    funext k
    exact smul_comm _ _ _
  obtain ⟨hG,hCap⟩ := near_charge_budget c L B t (hw m)
  rw [he, normAmp_smul_eq hG,Complex.norm_I,one_mul]
  refine ⟨amplitude_smul _ hG,hCap,?_⟩
  let V (k : Space3) := W k * labelWeight m k
  have hDom (k : Space3) : |V k| ≤ c.length^2 * |labelWeight (m+2) k| := by
    have hW : 0 ≤ W k := by unfold W newtonChargeWeight; split <;> positivity
    have hWW : W k ≤ c.length^2 * (1+‖k‖)^2 := by
      rw [← mul_pow]
      exact (newtonChargeWeight_le_square c L B t k).trans (pow_le_pow_left₀
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)) _)
    unfold V
    rw [ abs_of_nonneg (mul_nonneg hW (labelWeight_nonneg _ _)),
      abs_of_nonneg (labelWeight_nonneg _ _)]
    refine (mul_le_mul_of_nonneg_right hWW (labelWeight_nonneg _ _)).trans_eq ?_
    unfold labelWeight
    rw [pow_add]
    ring
  have hBudget := (weightAmp_budget hf
    ((newtonChargeWeight_measurable c L B t).mul (LabelBounds.measurable_labelWeight m))
    (hw (m+2)) (sq_nonneg _) hDom).2
  have hEq : weightAmp W (weightAmp (labelWeight m) f) = weightAmp V f := by
    funext k
    simp only [weightAmp,V,Complex.ofReal_mul,mul_smul]
  rw [hEq]
  exact hBudget

end QG.Scalar.Dynamics.Einstein
