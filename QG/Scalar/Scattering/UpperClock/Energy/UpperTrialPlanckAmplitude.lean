import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedConeSum

/-! Convert an ordered trial amplitude to the energy coordinates by the Planck mass. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson
open private trialOrderedSq_smul trialOrderedFlux_smul
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedConeSum
open private angularDensityEnergy angularDensityFlux
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedMeasured

def trialPlanckAmplitude (c : Constants) (y : Amp) : Amp :=
  (((Real.sqrt c.mass)⁻¹ : ℝ) : ℂ) • y

private theorem trialPlanckAmplitude_coeff_sq (c : Constants) :
    (Real.sqrt c.mass)⁻¹ ^ 2 = c.mass⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (show 0 ≤ c.mass from Real.sqrt_nonneg _)]

/-- Planck mass normalization scales the full energy and cone defect by the same factor. -/
theorem trialPlanckAmplitude_spec (c : Constants) {y : Amp} (hy : Amplitude y) :
    Amplitude (trialPlanckAmplitude c y) ∧
      normAmp (trialPlanckAmplitude c y)^2 = c.mass⁻¹ * normAmp y^2 ∧
      trialOrderedPhysicalDefect (trialPlanckAmplitude c y) = c.mass⁻¹ * trialOrderedPhysicalDefect y := by
  have hv : Amplitude (trialPlanckAmplitude c y) := amplitude_smul _ hy
  have hE : normAmp (trialPlanckAmplitude c y)^2 = c.mass⁻¹ * normAmp y^2 := by
    rw [← trialOrderedDensityEnergy_eq hv]
    unfold angularDensityEnergy
    simp_rw [trialPlanckAmplitude, trialOrderedSq_smul, trialPlanckAmplitude_coeff_sq]
    rw [integral_const_mul]
    exact congrArg (c.mass⁻¹ * ·) (trialOrderedDensityEnergy_eq hy)
  have hF : flux (trialPlanckAmplitude c y) = c.mass⁻¹ • flux y := by
    rw [trialPlanckAmplitude, trialOrderedFlux_smul, trialPlanckAmplitude_coeff_sq]
  refine ⟨hv,hE,?_⟩
  simp only [trialOrderedPhysicalDefect, hE, hF, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (show 0 ≤ c.mass from Real.sqrt_nonneg _)), mul_sub]

/-- Both measured coordinates acquire the inverse mass factor with the same cutoff. -/
theorem trialPlanckAmplitude_measured (c : Constants) (y : Amp) (Θ : Space3 → ℝ) :
    trialOrderedMeasuredV (trialPlanckAmplitude c y) Θ = c.mass⁻¹ * trialOrderedMeasuredV y Θ ∧
      trialOrderedMeasuredB (trialPlanckAmplitude c y) Θ = c.mass⁻¹ • trialOrderedMeasuredB y Θ := by
  have hρ (k : Space3) : Θ k ^ 2 * sq (trialPlanckAmplitude c y) k =
      c.mass⁻¹ * (Θ k ^ 2 * sq y k) := by
    rw [trialPlanckAmplitude, trialOrderedSq_smul, trialPlanckAmplitude_coeff_sq, mul_left_comm]
  constructor
  · unfold trialOrderedMeasuredV angularDensityEnergy
    simp_rw [hρ, integral_const_mul]
  · unfold trialOrderedMeasuredB angularDensityFlux
    have h (k : Space3) : ((Θ k ^ 2 * sq (trialPlanckAmplitude c y) k) / ‖k‖) • k =
        c.mass⁻¹ • (((Θ k ^ 2 * sq y k) / ‖k‖) • k) := by
      rw [hρ, mul_div_assoc, smul_smul]
    simp_rw [h, integral_smul]

end QG.Scalar.Scattering
