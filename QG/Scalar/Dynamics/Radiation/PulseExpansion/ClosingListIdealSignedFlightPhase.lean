import QG.Scalar.Dynamics.Radiation.SoftModes.PulseSignedModes

/-! The product of signed phases of the three legs in each cubic mode. -/

noncomputable section

open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

private theorem pulseModePhase_prod (s : ℝ) (k : Shell 3) (b : Fin 3 → Bool) :
    (∏ j, Complex.exp (Complex.I * (s * pulseLegSign (b j) * ‖k j‖ : ℝ))) =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) := by
  rw [← Complex.exp_sum]
  congr 1
  simp only [pulseModeRate, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem pulseModeTensor_freeFlight (s : ℝ) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeTensor (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseModeTensor f k b := by
  simp only [pulseModeTensor, pulseLegMode_freeFlight, pulseSignedLeg_smul]
  rw [ContinuousMultilinearMap.map_smul_univ, pulseModePhase_prod, smul_eq_mul]

private theorem pulseModeWhite_freeFlight (s : ℝ) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeWhite (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseModeWhite f k b := by
  simp only [pulseModeWhite, pulseLegMode_freeFlight, map_smul]
  rw [ContinuousMultilinearMap.map_smul_univ, pulseModePhase_prod, smul_eq_mul]

private theorem pulseModeMixed_freeFlight (s : ℝ) (f : Amp) (k : Shell 3) (b : Fin 3 → Bool) :
    pulseModeMixed (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseModeMixed f k b := by
  rw [← pulseModePhase_prod, Fin.prod_univ_three]
  simp only [pulseModeMixed, pulseLegMode_freeFlight, Pi.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- The energy mode is multiplied by the product of its three leg phases. -/
theorem pulseEnergyMode_freeFlight (c : Constants) (s : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    pulseEnergyMode c (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseEnergyMode c f k b := by
  simp only [pulseEnergyMode, pulseModeTensor_freeFlight, pulseModeMixed_freeFlight]
  ring

/-- The shear mode has the same signed phase as the energy mode. -/
theorem pulseShearMode_freeFlight (c : Constants) (s : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    pulseShearMode c (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseShearMode c f k b := by
  simp only [pulseShearMode, pulseModeWhite_freeFlight, pulseModeMixed_freeFlight]
  ring

theorem pulseBracketMode_freeFlight (c : Constants) (s : ℝ) (f : Amp) (k : Shell 3)
    (b : Fin 3 → Bool) :
    pulseBracketMode c (freeFlight s f) k b =
      Complex.exp ((s : ℂ) * (Complex.I * pulseModeRate k b)) * pulseBracketMode c f k b := by
  simp only [pulseBracketMode, pulseEnergyMode_freeFlight, pulseShearMode_freeFlight]
  ring

end QG.Scalar.Dynamics.Radiation
