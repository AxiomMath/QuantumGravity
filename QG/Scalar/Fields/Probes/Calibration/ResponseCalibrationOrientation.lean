import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveCombined

/-! The scalar convention of the measured cubic before Wick polarization. -/

noncomputable section
open MeasureTheory
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering

private theorem measured_localized_slot_smul (g θ θ' : Space3 → ℝ) (b : Space3)
    (w : Space3 → ℝ) (z : ℂ) (f : Amp) :
    trialLocalizedWave g θ θ' b (weightedAmp (z • f) w) =
      z • trialLocalizedWave g θ θ' b (weightedAmp f w) := by
  funext p a
  simp only [trialLocalizedWave, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  have h : (∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * weightedAmp (z • f) w k d)) =
      z * ∫ k, trialWindowKernel g b p k * ((θ k : ℂ) * weightedAmp f w k d) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with k
    simp only [weightedAmp, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  rw [h]
  ring

private theorem measured_cubic_first_smul (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (z : ℂ) (f g h : Amp) :
    responseCalibrationCubicValue c j ρ μ s (z • f) g h =
      z * responseCalibrationCubicValue c j ρ μ s f g h := by
  unfold responseCalibrationCubicValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [spinTriple, Pi.smul_apply, smul_eq_mul]
  ring

/-- The first cubic slot of the currently measured value is complex linear.
It therefore has the incoming, not outgoing, phase convention. -/
theorem responseCalibration_measuredFive_cubicSlotTwo_smul (c : Constants) (j : ℕ)
    (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ)
    (mark : Fin 5 → Option Bool) (z : ℂ) (f : Fin 5 → Amp) :
    responseCalibrationFiveValue c j ρ μ g b r t s mark (Function.update f (2 : Fin 5) (z • f 2)) =
      z * responseCalibrationFiveValue c j ρ μ g b r t s mark f := by
  unfold responseCalibrationFiveValue
  dsimp only
  rw [Function.update_of_ne (by decide : (0 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 5) ≠ 2),
    Function.update_self,
    Function.update_of_ne (by decide : (3 : Fin 5) ≠ 2),
    Function.update_of_ne (by decide : (4 : Fin 5) ≠ 2),
    measured_localized_slot_smul, measured_cubic_first_smul]
  ring

/-- An outgoing phase rule would force the measured value to vanish on
that choice of test columns. This is a consequence of the two different
responses to the same unit phase. -/
theorem responseCalibration_measuredFive_outgoingSlotTwo_of_phase (c : Constants) (j : ℕ)
    (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ)
    (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp)
    (h : responseCalibrationFiveValue c j ρ μ g b r t s mark
      (Function.update f (2 : Fin 5) (Complex.I • f 2)) =
        conj Complex.I * responseCalibrationFiveValue c j ρ μ g b r t s mark f) :
    responseCalibrationFiveValue c j ρ μ g b r t s mark f = 0 := by
  rw [responseCalibration_measuredFive_cubicSlotTwo_smul, Complex.conj_I] at h
  have hz : (2 * Complex.I) * responseCalibrationFiveValue c j ρ μ g b r t s mark f = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

end QG.Scalar.Fields
