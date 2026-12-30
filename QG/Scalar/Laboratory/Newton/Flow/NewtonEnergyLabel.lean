import QG.Canonical.CarrierLabels
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Newton.Shear.NewtonInfraredLabel

/-! Energy and label norm estimates for the fitted Newton motion. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

/-- One additional label order controls the corresponding energy norm. -/
theorem newton_energy_label (c : Constants) (m : ℕ) {f : Amp} (hf : Amplitude f)
    (h : Amplitude (weightAmp (labelWeight (m + 1)) f)) :
    X m (toEnergy c f) ∧
      xNorm m (toEnergy c f) ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight (m + 1)) f) := by
  let w (k : Space3) := bracket k ^ m * Real.sqrt (c.hbar * ‖k‖)
  have hw : Measurable w := by unfold w bracket; fun_prop
  have hWeight : xWeight m (toEnergy c f) = weightAmp w f := by
    funext k
    simp only [xWeight, toEnergy, weightedAmp, weightAmp, w, Complex.coe_smul, mul_smul]
  rw [X, xNorm, hWeight]
  refine weightAmp_budget hf hw h (Real.sqrt_nonneg _) fun k => ?_
  have hw₀ : 0 ≤ w k :=
    mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hw₀, abs_of_nonneg (labelWeight_nonneg _ _)]
  exact Canonical.CarrierLabels.phaseBound c m k

/-- On the large-scale tail, the zeroth label and order-17 energy
allowances give the order-17 label allowance for every scaled velocity. -/
theorem newton_label_velocity (c : Constants) :
    ∀ᶠ L : ℝ in atTop, ∀ {g : Amp}, Amplitude (weightAmp (labelWeight 0) g) →
      Amplitude (weightAmp (labelWeight 17) g) → X 17 (toEnergy c g) →
      normAmp (weightAmp (labelWeight 0) g) ≤ L ^ (3 / 2 : ℝ) →
      xNorm 17 (toEnergy c g) ≤ L ^ (3 / 2 : ℝ) →
      normAmp (weightAmp (labelWeight 17) g) ≤ L ^ 2 := by
  let C := (2 : ℝ)^17 + (2 : ℝ)^(17 + 1) / Real.sqrt c.hbar
  have hGrow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hGrow.eventually_ge_atTop C] with L hL hC
  intro g h₀ h₁₇ he hIR hE
  calc
    _ ≤ (2 : ℝ)^17 * normAmp (weightAmp (labelWeight 0) g) +
        ((2 : ℝ)^(17 + 1) / Real.sqrt c.hbar) * xNorm 17 (toEnergy c g) :=
      newton_label_norm_le_of_energy c 17 h₀ h₁₇ he
    _ ≤ C * L ^ (3 / 2 : ℝ) := by
      dsimp only [C]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hIR (by positivity))
        (mul_le_mul_of_nonneg_left hE (by positivity))
    _ ≤ L ^ (1 / 2 : ℝ) * L ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hL.le _)
    _ = L ^ 2 := by
      rw [← Real.rpow_add hL, ← Real.rpow_natCast L 2]
      norm_num

end QG.Scalar.Laboratory
