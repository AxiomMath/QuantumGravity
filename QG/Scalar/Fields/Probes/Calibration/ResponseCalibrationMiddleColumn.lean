import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPolarizedKernel

/-! The original divided leg is the integral of the literal middle column. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

/-- Applying the marked Cartesian column to an incident mode gives the
same localized divided leg, component by component. Both appearances of
the annular cutoff in the Cartesian form reduce to the literal one. -/
theorem responseCalibration_dividedLeg_eq_localColumn (c : Constants) (g : Space3 → ℝ)
    (s r : ℝ) (mark : Option Bool) (pair : Bool) (b : Space3) (f : Amp) (p : Space3)
    (a : Component) :
    responseCalibrationDividedLeg c g s r mark pair b f p a =
      ∑ d, ∫ q, responseCalibrationLocalColumn c g r s pair mark b d q p a * f q d := by
  unfold responseCalibrationDividedLeg trialLocalizedWave
  apply Finset.sum_congr rfl
  intro d _
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    simp only [responseCalibrationLocalColumn, weightedAmp, Pi.smul_apply, Complex.real_smul,
      Complex.ofReal_mul]
    cases pair <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> ring

end QG.Scalar.Fields
