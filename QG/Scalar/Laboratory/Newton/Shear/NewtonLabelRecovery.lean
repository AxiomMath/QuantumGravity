import QG.Scalar.Laboratory.Newton.Shear.NewtonInfraredLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedVelocity

/-! Recovery of physical label amplitudes from the first label and smooth energy. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open Geometry.Dirichlet (amplitude_norm_of_order)
open private irWeight irWeight_meas irWeight_nonneg pointMul pointMul_bound toAmp_pointMul
  from QG.Scalar.Fields.Operators.Infrared
open private infrared_label_weight_le from QG.Scalar.Laboratory.Newton.Shear.NewtonInfraredLabel
open private labelWeight_nonneg from QG.Boson.LabelBounds.Schwartz

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem label_weight_toAmp (c : Constants) (m : ℕ) (y : Amp) :
    weightAmp (labelWeight m) (toAmp c y) =
      weightAmp (fun k => labelWeight m k * irWeight c k) y := by
  funext k i
  simp only [irWeight, weightAmp, toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul, Complex.ofReal_mul, mul_assoc]

private theorem first_weight_toAmp (c : Constants) (y : Amp) :
    weightAmp (labelWeight 1) (toAmp c y) = weightAmp (newtonFirstWeight c) y :=
  label_weight_toAmp c 1 y

/-- A smooth energy amplitude with a finite first label norm determines a
physical amplitude in every label order. -/
theorem newton_label_recovery (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (hFirst : Amplitude (weightAmp (newtonFirstWeight c) y)) :
    Amplitude (toAmp c y) ∧ ∀ j, Amplitude (weightAmp (labelWeight j) (toAmp c y)) := by
  have hBase := (amplitude_norm_of_order (hy 2)).1
  have hOne (k : Space3) : 1 ≤ labelWeight 1 k := by
    rw [labelWeight, pow_one]
    exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hAmp : Amplitude (toAmp c y) := by
    rw [toAmp_pointMul]
    refine (pointMul_bound hBase (Complex.continuous_ofReal.measurable.comp (irWeight_meas c))
      hFirst (K := 1) (fun k => ?_)).1
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (irWeight_nonneg c k),
      Real.norm_of_nonneg (newtonFirstWeight_nonneg c k), one_mul]
    exact le_mul_of_one_le_left (irWeight_nonneg c k) (hOne k)
  refine ⟨hAmp, fun m => ?_⟩
  rw [label_weight_toAmp]
  let P := (2 : ℝ) ^ m
  let Q := (2 : ℝ) ^ (m + 1) / Real.sqrt c.hbar
  let bound (k : Space3) := P * newtonFirstWeight c k + Q * bracket k ^ m
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hBound (k : Space3) : 0 ≤ bound k := by
    unfold bound P
    positivity [newtonFirstWeight_nonneg c k, show 0 ≤ bracket k from Real.sqrt_nonneg _]
  have hMajor : Amplitude (weightAmp bound y) := by
    have hEq : weightAmp bound y =
        (P : ℂ) • weightAmp (newtonFirstWeight c) y + (Q : ℂ) • xWeight m y := by
      funext k i
      simp only [bound, weightAmp, xWeight, weightedAmp, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [hEq]
    exact amplitude_add (amplitude_smul _ hFirst) (amplitude_smul _ (hy m))
  have hLow (k : Space3) : labelWeight 0 k ≤ labelWeight 1 k := by
    simp only [labelWeight, pow_zero, one_mul, pow_one]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
  have hSqrt (k : Space3) : Real.sqrt (c.hbar * ‖k‖) * irWeight c k ≤ 1 := by
    unfold irWeight
    by_cases hk : Real.sqrt (c.hbar * ‖k‖) = 0
    · rw [hk, zero_mul]
      exact zero_le_one
    · rw [mul_inv_cancel₀ hk]
  have hPoint (k : Space3) : labelWeight m k * irWeight c k ≤ bound k := by
    calc
      _ ≤ (P * labelWeight 0 k + Q * bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)) *
          irWeight c k :=
        mul_le_mul_of_nonneg_right (infrared_label_weight_le c m k) (irWeight_nonneg c k)
      _ = P * (labelWeight 0 k * irWeight c k) +
          (Q * bracket k ^ m) * (Real.sqrt (c.hbar * ‖k‖) * irWeight c k) := by ring
      _ ≤ P * newtonFirstWeight c k + (Q * bracket k ^ m) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hLow k) (irWeight_nonneg c k)) (by unfold P; positivity))
          (mul_le_mul_of_nonneg_left (hSqrt k)
            (mul_nonneg hQ (pow_nonneg (Real.sqrt_nonneg _) _)))
      _ = bound k := by rw [mul_one]
  refine (pointMul_bound hBase (Complex.continuous_ofReal.measurable.comp
    ((LabelBounds.measurable_labelWeight m).mul (irWeight_meas c))) hMajor (K := 1) (fun k => ?_)).1
  simpa only [Function.comp_apply, Pi.mul_apply, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (labelWeight_nonneg m k) (irWeight_nonneg c k)),
    Real.norm_of_nonneg (hBound k), one_mul] using hPoint k

end QG.Scalar.Laboratory
